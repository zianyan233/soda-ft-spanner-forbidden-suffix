# A forbidden-suffix proof of the uniform fault-tolerant spanner bound

[Zenodo archive](https://doi.org/10.5281/zenodo.25835523)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

Another proof of a known answer to [Bodwin–Dinitz–Parter–Vassilevska Williams, SODA 2018, p. 1885, after Theorem 1.1](https://groups.csail.mit.edu/tds/papers/Parter/SODA18.pdf#page=2). Exponential dependence on k is unnecessary, as shown by [Bodwin–Patel, Corollary 2](https://arxiv.org/pdf/1812.05778v2#page=2). For all integers k,f ≥ 1, in each of the vertex and edge fault models, every exact greedy run on a finite simple undirected real-weighted graph with no negative closed walk gives stretch 2k−1 after every set of at most f failures, with at most 48 f^(1−1/k) n^(1+1/k) edges. Skew set pairs and discounted forbidden suffixes replace high-girth sampling. Rooted path growth with prefix-dependent cancellations is additional. No priority, faster implementation or optimal edge-fault exponent is claimed.

[Bodwin、Dinitz、Parter、Vassilevska Williams，SODA 2018 第 1885 页定理 1.1 后未编号问题](https://groups.csail.mit.edu/tds/papers/Parter/SODA18.pdf#page=2)已知否定答案的另一证明。[Bodwin–Patel 推论 2](https://arxiv.org/pdf/1812.05778v2#page=2)已证明关于 k 的指数损失并非必需。任意整数 k,f≥1、任意无负闭游走的有限简单无向实权图，分别在点、边容错下，精确贪心的任意同权顺序都给出至多 48 f^(1−1/k)n^(1+1/k) 条边，至多 f 个故障后所有存活点对的伸长不超过 2k−1。以斜交集与禁后缀折现替代高围长抽样。逐前缀取消选择下的有根路径增长是附加结论。不主张首创、更快实现或边容错最优指数。

## Verification

Lean 4.36.0 with precompiled Mathlib v4.36.0. Thirteen standard-axiom reports. Checked the skew set-pair bound by exterior algebra, numerical capacity, discounting, finite peeling with a reserve, normalized row and column sums, the conditional dense implication and final power estimate. Graph-to-set and graph-to-counting reductions, algorithm, adaptive interpretation and taking roots are on paper. Use a trusted installed toolchain, a trusted nonempty absolute LEAN_PATH and sh verify.sh. The PDF was built separately with cached Tectonic.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Bodwin, Dinitz, Parter and Vassilevska Williams · SODA 2018, 1884–1900 · Theorem 1.1 and question on p. 1885](https://groups.csail.mit.edu/tds/papers/Parter/SODA18.pdf#page=2)
- [SODA 2018 · proceedings record](https://doi.org/10.1137/1.9781611975031.123)
- [Bodwin and Patel · PODC 2019 · Corollary 2, Lemmas 3–4](https://arxiv.org/pdf/1812.05778v2#page=2)
- [Bodwin, Dinitz and Robelle · polynomial-time vertex construction, SODA 2021](https://doi.org/10.1137/1.9781611976465.174)
- [Bodwin, Dinitz and Robelle · edge-fault dispersion, Lemma 4.6](https://arxiv.org/pdf/2102.11360#page=12)
- [Scott and Wilmer · skew two families, Theorem 4.3](https://people.maths.ox.ac.uk/scott/Papers/twofamilies.pdf)
- [Bui and Rosenfeld · forbidden factors, Theorem 1](https://arxiv.org/pdf/2410.19654v2#page=2)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
