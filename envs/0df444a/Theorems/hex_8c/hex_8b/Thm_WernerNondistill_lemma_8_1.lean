-- Prove2me | Theorems.hex_8c.hex_8b.Thm_WernerNondistill_lemma_8_1
-- name    : WernerNondistill.lemma_8_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:07.475486+00:00
-- url     : https://prove2.me/theorems/8c8be7ff-962c-5038-84cd-6a65d5e38c9a
-- title:
--   Lemma 8.1 — rank-one witnesses: $q_k(\alpha,C)\ge0$ for $\mathrm{rank}C\le1$, $\alpha\in[-1,1]$
-- statement:
--   For every $k\ge1$, finite-dimensional $H_1,\dots,H_k$ (unequal dimensions and dimension one allowed), every $\alpha\in[-1,1]$ and every $C\in L(H_1\otimes\cdots\otimes H_k)$ of rank at most one, $q_k(\alpha,C)\ge0$.
--
--   Differences from the source:
--   - encoding: H_i finite-dimensional → H_i = ℂ^{ι i} for arbitrary finite index types; reason: Lean convention; all finite dimensions
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Lemma 8.1, p. 14

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Lemma 8.1, p. 14: "(Rank-one witnesses). For every `k ≥ 1`, every `α ∈ [−1, 1]`, and every
operator `C` of rank at most one, `q_k(α, C) ≥ 0` (76)."

Local dimensions arbitrary (one-dimensional factors included, p. 14).
-/

open Matrix

namespace WernerNondistill

/-- **Lemma 8.1** (rank-one witnesses). For `k ≥ 1`, `α ∈ [−1, 1]` and `C ∈ L(H1 ⊗ ⋯ ⊗ Hk)` of rank
at most one, `q_k(α, C) ≥ 0`. -/
theorem lemma_8_1 (k : ℕ) (hk : 1 ≤ k) {ι : Fin k → Type} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (α : ℝ) (hα1 : -1 ≤ α) (hα2 : α ≤ 1)
    (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (hC : C.rank ≤ 1) : 0 ≤ qForm α C := by sorry

end WernerNondistill
