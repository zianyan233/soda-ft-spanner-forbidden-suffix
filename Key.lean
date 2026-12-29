import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset Module
open scoped BigOperators
noncomputable section
namespace Suffix

/- A vertex is represented by a distinct rational number. -/
abbrev Space (d : ℕ) := Fin d → ℚ
def moment (d : ℕ) (x : ℚ) : Space d := fun t => x ^ t.val

def blade {a : ℕ} (d : ℕ) (x : Fin a → ℚ) : ⋀[ℚ]^a (Space d) :=
  exteriorPower.ιMulti ℚ a (moment d ∘ x)

theorem join {a b : ℕ} (x : Fin a → ℚ) (y : Fin b → ℚ) :
    exteriorPower.wedge ℚ (Space (a+b)) a b (blade (a+b) x) (blade (a+b) y) =
      blade (a+b) (Fin.append x y) := by
  apply Subtype.ext
  simp only [blade, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1
  funext t
  refine Fin.addCases ?_ ?_ t
  · intro i
    simp [Fin.append_left]
  · intro i
    simp [Fin.append_right]

theorem valid {d : ℕ} (x : Fin d → ℚ) (h : Function.Injective x) : blade d x ≠ 0 := by
  intro hz
  let L : Space d [⋀^Fin d]→ₗ[ℚ] ℚ := Matrix.detRowAlternating
  have e := congrArg (exteriorPower.alternatingMapLinearEquiv L) hz
  rw [blade, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, map_zero] at e
  apply Matrix.det_vandermonde_ne_zero_iff.mpr h
  change L (Matrix.vandermonde x) = 0
  have hv : (Matrix.vandermonde x : Fin d → Space d) = moment d ∘ x := by
    funext i j
    exact Matrix.vandermonde_apply x i j
  rwa [hv]

theorem hit {a b : ℕ} (x : Fin a → ℚ) (y : Fin b → ℚ)
    (h : ∃ u v, x u = y v) : blade (a+b) (Fin.append x y) = 0 := by
  obtain ⟨u,v,h⟩ := h
  apply AlternatingMap.map_eq_zero_of_eq _ _ (i := Fin.castAdd b u) (j := Fin.natAdd a v)
  · simp [Fin.append_left, Fin.append_right,h]
  · intro e
    have t := congrArg Fin.val e
    simp at t
    omega

theorem skew {a b n : ℕ} (x : Fin n → Fin a → ℚ) (y : Fin n → Fin b → ℚ)
    (clean : ∀ i, Function.Injective (Fin.append (x i) (y i)))
    (cross : ∀ i j, i < j → ∃ u v, x i u = y j v) :
    n ≤ (a+b).choose a := by
  classical
  let w := fun i => blade (a+b) (x i)
  have li : LinearIndependent ℚ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra! ha
    let s := univ.filter fun i => g i ≠ 0
    have hs : s.Nonempty := by simpa [s, Finset.Nonempty] using ha
    let j := s.max' hs
    have hj : g j ≠ 0 := (mem_filter.mp (max'_mem s hs)).2
    let L := (exteriorPower.wedge ℚ (Space (a+b)) a b).flip (blade (a+b) (y j))
    have ev (i : Fin n) : L (w i) = blade (a+b) (Fin.append (x i) (y j)) := join _ _
    have eq := congrArg L hg
    rw [map_sum, map_zero, sum_eq_single j] at eq
    · rw [map_smul, ev] at eq
      exact (smul_ne_zero hj (valid _ (clean j))) eq
    · intro i _ hij
      by_cases z : g i = 0
      · simp [z]
      have ij : i < j := lt_of_le_of_ne (le_max' s i (mem_filter.mpr ⟨mem_univ _,z⟩)) hij
      rw [map_smul, ev, hit _ _ (cross i j ij), smul_zero]
    · simp
  simpa [Space, exteriorPower.finrank_eq] using li.fintype_card_le_finrank

theorem capacity (a f : ℕ) (hf : 1 ≤ f) :
    (((a + (a+1)*f).choose a : ℕ) : ℝ) ≤ (9*(f : ℝ))^a := by
  by_cases hz : a = 0
  · simp [hz]
  have ha : 1 ≤ a := by omega
  have hn : a + (a+1)*f ≤ 3*f*a := by nlinarith
  have hn' : (↑(a + (a+1)*f) : ℝ) ≤ 3*f*a := by exact_mod_cast hn
  have he : (a:ℝ)^a / (a.factorial:ℝ) ≤ 3^a := by
    apply (Real.pow_div_factorial_le_exp (a:ℝ) (by positivity : (0:ℝ) ≤ a) a).trans
    have hi := Real.exp_nat_mul 1 a
    rw [mul_one] at hi
    rw [hi]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  calc
    _ ≤ (↑(a + (a+1)*f) : ℝ)^a / (a.factorial:ℝ) := Nat.choose_le_pow_div _ _
    _ ≤ (3*(f:ℝ)*a)^a / (a.factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn' _) (by positivity)
    _ = (3*(f:ℝ))^a * ((a:ℝ)^a / (a.factorial:ℝ)) := by rw [mul_pow,mul_div_assoc]
    _ ≤ (3*(f:ℝ))^a * 3^a := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [← mul_pow]; ring

theorem packing {a f n : ℕ} (hf : 1 ≤ f)
    (x : Fin n → Fin a → ℚ) (y : Fin n → Fin ((a+1)*f) → ℚ)
    (clean : ∀ i, Function.Injective (Fin.append (x i) (y i)))
    (cross : ∀ i j, i < j → ∃ u v, x i u = y j v) :
    (n : ℝ) ≤ (9*(f:ℝ))^a :=
  le_trans (by exact_mod_cast skew x y clean cross) (capacity a f hf)

theorem discounted (m f R : ℝ) (hm : 0 ≤ m) (hf : 0 < f) (hr : 24*f ≤ R)
    (k : ℕ) (B : ℕ → ℝ) (cap : ∀ i < k, B i ≤ 6*m*f*(9*f)^i) :
    (∑ i ∈ range k, B i / R^(i+1)) ≤ 2*m/5 := by
  have r : 0 < R := by linarith
  let q := 9*f/R
  calc
    _ ≤ ∑ i ∈ range k, ((2*m/5)*q^i - (2*m/5)*q^(i+1)) := by
      apply sum_le_sum
      intro i hi
      have hb := cap i (mem_range.mp hi)
      dsimp [q]
      simp only [pow_succ, div_pow]
      field_simp
      nlinarith [mul_nonneg (mul_nonneg hm (show 0 ≤ R-24*f by linarith))
        (show 0 ≤ (9*f)^i by positivity), show 0 ≤ m*f*(9*f)^i by positivity]
    _ = 2*m/5 - 2*m/5*q^k := by
      simpa using sum_range_sub' (fun i => 2*m/5*q^i) k
    _ ≤ _ := sub_le_self _ (by unfold q; positivity)

theorem peel {V : Type} [DecidableEq V] (s : Finset V)
    (W : Finset V → ℝ) (cost : V → ℝ) (empty : W ∅ = 0)
    (reserve : ℝ) (hres : 0 ≤ reserve) (budget : (∑ v ∈ s, cost v) + reserve < W s) :
    ∃ t ⊆ s, t.Nonempty ∧ (∑ v ∈ t, cost v) + reserve < W t ∧ ∀ v ∈ t, cost v ≤ W t - W (t.erase v) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ok : ∀ v ∈ s, cost v ≤ W s - W (s.erase v)
    · refine ⟨s, Subset.rfl, ?_, budget, ok⟩
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,empty,sum_empty] at budget
      linarith
    push Not at ok
    obtain ⟨v,hv,bad⟩ := ok
    have b : (∑ u ∈ s.erase v, cost u) + reserve < W (s.erase v) := by
      linarith [sum_erase_add _ cost hv]
    obtain ⟨t,ht,hne,h⟩ := ih _ (erase_ssubset hv) b
    exact ⟨t,ht.trans (erase_subset _ _),hne,h⟩

/- p is normalized by R^length. L i j charges a rejected extension
   from length i to the start of its shortest bad suffix at depth j. -/
theorem suffixBalance (k : ℕ) (p e : ℕ → ℝ) (L : ℕ → ℕ → ℝ)
    (rows : ∀ i < k, e i ≤ p (i+1) + ∑ j ∈ range k, L i j)
    (cols : ∀ j < k, p j + ∑ i ∈ range k, L i j ≤ e j) :
    p 0 ≤ p k := by
  have a := sum_le_sum (s := range k) fun i hi => rows i (mem_range.mp hi)
  have b := sum_le_sum (s := range k) fun j hj => cols j (mem_range.mp hj)
  rw [sum_add_distrib, sum_comm (f := L)] at a
  rw [sum_add_distrib] at b
  have c := sum_range_sub p k
  rw [sum_sub_distrib] at c
  linarith

theorem coreGrowth {V : Type} (s : Finset V) (R : ℝ) (hr : 0 < R)
    (k : ℕ) (deg cost : V → ℝ)
    (surplus : ∀ v ∈ s, R + cost v ≤ deg v)
    (P : ℕ → ℝ) (A : ℕ → V → ℝ) (L : ℕ → ℕ → ℝ)
    (start : P 0 = 1)
    (pos : ∀ i < k, ∀ v ∈ s, 0 ≤ A i v)
    (ends : ∀ i < k, P i = ∑ v ∈ s, A i v)
    (extend : ∀ i < k, (∑ v ∈ s, A i v * deg v) / R^(i+1) ≤
        P (i+1) / R^(i+1) + ∑ j ∈ range k, L i j)
    (charge : ∀ j < k, ∑ i ∈ range k, L i j ≤
        (∑ v ∈ s, A j v * cost v) / R^(j+1)) :
    R^k ≤ P k := by
  have h := suffixBalance k (fun i => P i / R^i)
      (fun i => (∑ v ∈ s, A i v * deg v) / R^(i+1)) L extend (by
    intro j hj
    apply le_trans (add_le_add_right (charge j hj) _)
    have hsum : (∑ v ∈ s, A j v) * R + (∑ v ∈ s, A j v * cost v) ≤
        ∑ v ∈ s, A j v * deg v := by
      rw [sum_mul, ← sum_add_distrib]
      apply sum_le_sum
      intro v hv
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (surplus v hv) (pos j hj v hv)
    rw [ends j hj,pow_succ]
    field_simp
    linarith)
  simpa [start, le_div_iff₀ (pow_pos hr k)] using h

theorem totalCost {V : Type} (s : Finset V) (m f R : ℝ)
    (hm : 0 ≤ m) (hf : 0 < f) (hr : 24*f ≤ R)
    (k : ℕ) (B : V → ℕ → ℝ)
    (bad : ∀ i < k, ∑ v ∈ s, B v i ≤ 6*m*f*(9*f)^i) :
    (∑ v ∈ s, ∑ i ∈ range k, B v i / R^(i+1)) ≤ 2*m/5 := by
  rw [sum_comm]
  simp_rw [div_eq_mul_inv, ← sum_mul, ← div_eq_mul_inv]
  exact discounted m f R hm hf hr k _ bad

/-- Combined counting theorem, conditional on endpoint multiplicities and
    the combinatorial interpretation of the ledger. Here k = a+1. -/
theorem dense {V : Type} [DecidableEq V] (s : Finset V)
    (W : Finset V → ℝ) (empty : W ∅ = 0)
    (a : ℕ) (m f R n : ℝ) (mpos : 0 < m) (fpos : 0 < f)
    (size : (s.card:ℝ) = n) (edges : W s = m)
    (eqR : 2*n*R = m) (hr : 24*f ≤ R)
    (B : V → ℕ → ℝ) (bad : ∀ i < a, ∑ v ∈ s, B v i ≤ 6*m*f*(9*f)^i)
    (nonneg : ∀ v, ∀ i < a, 0 ≤ B v i)
    (ledger : ∀ t ⊆ s, t.Nonempty → m/25 < W t →
      ∃ (P : ℕ → ℝ) (A : ℕ → V → ℝ) (L : ℕ → ℕ → ℝ),
        P 0 = 1 ∧
        (∀ i < a+1, ∀ v ∈ t, 0 ≤ A i v) ∧
        (∀ i < a+1, P i = ∑ v ∈ t, A i v) ∧
        (∀ i < a+1, (∑ v ∈ t, A i v * (W t - W (t.erase v) - R/10)) / R^(i+1) ≤
          P (i+1) / R^(i+1) + ∑ j ∈ range (a+1), L i j) ∧
        (∀ j < a+1, ∑ i ∈ range (a+1), L i j ≤
          (∑ v ∈ t, A j v * (∑ i ∈ range a, B v i / R^(i+1))) / R^(j+1)) ∧
        P (a+1) ≤ n*(9*f)^a) :
    R^(a+1) ≤ n*(9*f)^a := by
  let c := fun v => ∑ i ∈ range a, B v i / R^(i+1)
  have b : (∑ v ∈ s, (R + R/10 + c v)) + m/25 < W s := by
    have z : ∑ v ∈ s, c v ≤ 2*m/5 := totalCost s m f R mpos.le fpos hr a B bad
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, size, edges]
    linarith
  obtain ⟨t,ht,ne,keep,h⟩ := peel s W (fun v => R + R/10 + c v) empty (m/25) (by positivity) b
  have rpos : 0 < R := by linarith
  have z : 0 ≤ ∑ v ∈ t, (R + R/10 + c v) := by
    apply sum_nonneg
    intro v _
    have pc : 0 ≤ c v := sum_nonneg fun i hi =>
      div_nonneg (nonneg v i (mem_range.mp hi)) (by positivity)
    positivity
  have surv : ∀ v ∈ t, R + c v ≤ W t - W (t.erase v) - R/10 := by
    intro v hv
    linarith [h v hv]
  obtain ⟨P,A,L,h0,h1,h2,h3,h4,h5⟩ := ledger t ht ne (by linarith)
  exact (coreGrowth t R (by linarith) (a+1) (fun v => W t - W (t.erase v) - R/10)
    c surv P A L h0 h1 h2 h3 h4).trans h5

theorem uniform (a : ℕ) (m f n R : ℝ) (hm : 0 ≤ m) (hf : 0 < f)
    (hn : 0 < n) (triv : m ≤ n*n) (eqR : 2*n*R = m)
    (large : 24*f ≤ R → R^(a+1) ≤ n*(9*f)^a) :
    m^(a+1) ≤ 48^(a+1)*f^a*n^(a+2) := by
  by_cases h : R < 24*f
  · have low : m ≤ 48*f*n := by nlinarith
    calc
      _ = m^a*m := pow_succ _ _
      _ ≤ (48*f*n)^a * (n*n) :=
        mul_le_mul (pow_le_pow_left₀ hm low _) triv hm (by positivity)
      _ = 48^a*f^a*n^(a+2) := by rw [pow_add n a 2]; ring
      _ ≤ _ := by
        rw [pow_succ (48:ℝ) a]
        nlinarith [show 0 ≤ (48:ℝ)^a*f^a*n^(a+2) by positivity]
  · calc
      _ = (2*n)^(a+1)*R^(a+1) := by rw [← mul_pow,eqR]
      _ ≤ (2*n)^(a+1)*(n*(9*f)^a) :=
        mul_le_mul_of_nonneg_left (large (le_of_not_gt h)) (by positivity)
      _ = 2*18^a*f^a*n^(a+2) := by
        rw [pow_add n a 2, show (18:ℝ) = 2*9 by norm_num, mul_pow (2:ℝ) 9 a]; ring
      _ ≤ _ := by
        rw [pow_succ (48:ℝ) a, mul_comm ((48:ℝ)^a) 48]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (by norm_num : (2:ℝ) ≤ 48)
            (pow_le_pow_left₀ (by norm_num) (by norm_num : (18:ℝ) ≤ 48) a)
            (by positivity) (by norm_num)) (by positivity)) (by positivity)

#print axioms join
#print axioms valid
#print axioms hit
#print axioms skew
#print axioms capacity
#print axioms packing
#print axioms discounted
#print axioms peel
#print axioms suffixBalance
#print axioms coreGrowth
#print axioms totalCost
#print axioms dense
#print axioms uniform
end Suffix
