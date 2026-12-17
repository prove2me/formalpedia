-- Prove2me | Theorems.hex_6f.hex_a7.Thm_RandRegSparse_lemma_3_7
-- name    : RandRegSparse.lemma_3_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:47:26.660129+00:00
-- url     : https://prove2.me/theorems/6fa7fb06-ec02-56d1-a32c-8581b19b4af0
-- title:
--   Lemma 3.7 — convexity reduction to the extreme point $D^\star(t)$
-- statement:
--   Let $p\in(0,1)$ and let $n,d$ be arbitrary. For every $t\in[0,n/p]$ and $a>0$, the excess loss $F_a(D)=E_{G\sim G(n,n,d)}[(L(G,D)-a)^+]$ is convex on the slice $\Sigma_t=\{x\in[0,1/p]^n:\sum_jx_j=t\}$. Moreover, $F_a(D)\le F_a(D^\star(t))$ for every $D\in\Sigma_t$.
--
--   Differences from the source:
--   - encoding: G ∼ G(n,n,d), a multigraph → uniform bijection σ of half-edges Fin n × Fin d; the loss is taken on its support σ.Adj; reason: the LP (2.1) depends only on which pairs are joined (p. 10); same law
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Lemma 3.7, p. 14

import Mathlib
import Definitions.hex_23.hex_73.Def_RandRegSparse_ExcessLoss

namespace RandRegSparse

/-- **Lemma 3.7** (Convexity reduction; Li, Niu, Wei and Xu, Optimality of Random Regular Graphs
in Sparse Network Designs, arXiv:2606.14995v2, Lemma 3.7, p. 14). For every `t ∈ [0, n/p]` and
`a > 0`, the excess loss `F_a(D) = E_{G∼G(n,n,d)}[(L(G, D) − a)^+]` is convex on the slice `Σ_t`,
and `F_a(D) ≤ F_a(D⋆(t))` for every `D ∈ Σ_t`.

**Formalization Note.** `n, d` are arbitrary and `p ∈ (0, 1)`; `slice`, `dStar`, `excessLoss` are
`Σ_t`, `D⋆(t)` (3.11) and `F_a` (3.12). -/
theorem lemma_3_7 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (n d : ℕ) (t a : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) (n / p)) (ha : 0 < a) :
    ConvexOn ℝ (slice n p t) (excessLoss n d a) ∧
      ∀ D ∈ slice n p t, excessLoss n d a D ≤ excessLoss n d a (dStar n p t) := by sorry

end RandRegSparse
