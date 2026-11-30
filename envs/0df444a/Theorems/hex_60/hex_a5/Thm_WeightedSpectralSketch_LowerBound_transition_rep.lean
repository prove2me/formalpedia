-- Prove2me | Theorems.hex_60.hex_a5.Thm_WeightedSpectralSketch_LowerBound_transition_rep
-- name    : WeightedSpectralSketch.LowerBound.transition_rep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:08:15.002999+00:00
-- url     : https://prove2.me/theorems/60a56a3e-833f-56dc-8c7b-c2d4a057baa7
-- title:
--   A transition represents the difference of root-star terms with controlled coefficients
-- statement:
--   Let $B=[b_e:e\in\binom R2]$ be a sketch matrix on the ring $R$, $\sigma$ a labeling of the slots with reserve sets $\mathcal T_i$, auxiliary sets $\mathcal S_i$ and query endpoints $x,y$ in the spare slots of blocks $0$ and $\ell/2$ (with $\ell\ge2$). Suppose $i\to j$ is a transition. Then there are coefficients $f=(f_e)_{e\in\binom R2\setminus\{q\}}$, $q=xy$, with
--   $$B_{y,\mathcal T_i}\alpha^{(x)}_{y,\mathcal T_i}-B_{y,\mathcal T_j}\alpha^{(x)}_{y,\mathcal T_j}=\sum_{e\ne q}f_eb_e,$$
--   supported on $\binom{\mathcal T_i}2\cup\binom{\mathcal T_j}2\cup\{uv:u\in\mathcal S_i,\ v\in\mathcal T_i\cup\mathcal T_j\}$, such that
--   $$\sum_{u\in\mathcal S_i}\sum_{v\in\mathcal T_j}f_{uv}^2\le1\qquad(9)$$
--   and
--   $$\sum_{e\in\binom{\mathcal T_i}2\cup\binom{\mathcal T_j}2}f_e^2+\sum_{u\in\mathcal S_i}\sum_{v\in\mathcal T_i}f_{uv}^2\le2s+1.\qquad(10)$$
--
--   Only the edges between $\mathcal S_i$ and $\mathcal T_j$ cross blocks, and their squared coefficients sum to at most one; this is what makes the routing cost of a transition at most $L(i,j)^8$.
--
--   **Formalization Note** The root-star terms are the published `rootStar`, built from `minNormCoeff`; the hypothesis is `IsTransition B σ i j`. The support condition uses `IsWithin` and `IsBetween`.
-- source:
--   Y. Chen, Y. Chen, M. Yang, A Tight Superlinear Lower Bound on the Sketching Dimension of Weighted Spectral Sparsification, STOC 2027 submission #109, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/109.pdf, pp. 16–17, proof of Lemma 5.4 (the representation on E_1)

import Mathlib
import Definitions.hex_fd.hex_be.Def_WeightedSpectralSketch_LowerBound_Graph
import Definitions.hex_63.hex_6a.Def_WeightedSpectralSketch_LowerBound_Reserve

open Matrix

namespace WeightedSpectralSketch.LowerBound

open Classical in
/-- Proof of Lemma 5.4, pp. 16–17 (the representation on `E₁`): if `i → j` is a transition for the
ring labeling `σ`, then the difference of the root-star terms of `x` is `∑_{e ≠ q} f_e b_e` for some
`f` supported on `binom(T_i,2) ∪ binom(T_j,2) ∪ {uv : u ∈ S_i, v ∈ T_i ∪ T_j}` with
`∑_{u ∈ S_i, v ∈ T_j} f_{uv}² ≤ 1` (9) and
`∑_{e ∈ binom(T_i,2) ∪ binom(T_j,2)} f_e² + ∑_{u ∈ S_i, v ∈ T_i} f_{uv}² ≤ 2s + 1` (10). -/
theorem transition_rep {ℓ t s : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ)
    {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ}
    (B : Matrix (Fin N) (EdgeSlot R) ℝ) (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (i j : Fin ℓ)
    (htr : IsTransition B σ i j) :
    ∃ f : {e : EdgeSlot R // e.1 ≠ querySym σ} → ℝ,
      rootStar B σ i (spareX σ) - rootStar B σ j (spareX σ) = ∑ e, f e • Bᵀ e.1 ∧
      (∀ e, f e ≠ 0 → IsWithin (reserveSet σ i) e.1 ∨ IsWithin (reserveSet σ j) e.1 ∨
        IsBetween (auxSet σ i) (reserveSet σ i ∪ reserveSet σ j) e.1) ∧
      (∑ e, if IsBetween (auxSet σ i) (reserveSet σ j) e.1 then f e ^ 2 else 0) ≤ 1 ∧
      (∑ e, if IsWithin (reserveSet σ i) e.1 ∨ IsWithin (reserveSet σ j) e.1
          then f e ^ 2 else 0) +
        (∑ e, if IsBetween (auxSet σ i) (reserveSet σ i) e.1 then f e ^ 2 else 0) ≤
        2 * (s : ℝ) + 1 := by sorry

end WeightedSpectralSketch.LowerBound
