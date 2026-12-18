-- Prove2me | Theorems.hex_c6.hex_cb.Thm_WernerNondistill_theorem_8_3
-- name    : WernerNondistill.theorem_8_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:45:50.644227+00:00
-- url     : https://prove2.me/theorems/c6cb10f5-97b9-588f-9e1a-0a6b1d29f3f8
-- title:
--   Theorem 8.3 — rank-two cores on at most two copy blocks: $q_k(\alpha,C)\ge0$ for $\alpha\in[-\frac12,1]$
-- statement:
--   Let $C\in L(H_1\otimes\cdots\otimes H_k)$ be nonzero with $\mathrm{rank}C\le2$ and $C=C_{B_1}\otimes\cdots\otimes C_{B_m}$ for blocks $B_1,\dots,B_m$ of copies (local dimensions arbitrary). If every factor of rank two is supported on a block of at most two copies, then $q_k(\alpha,C)\ge0$ for every $\alpha\in[-\frac12,1]$; in particular $q_k(-\frac12,C)$ is not negative, so such a $C$ cannot witness $k$-copy distillability at the endpoint.
--
--   Differences from the source:
--   - generalization: a partition {B1, …, Bm} of [k] (k ≥ 1) → a block map blk : Fin k → Fin m, empty blocks allowed; k ∈ ℕ; reason: a partition is a block map with nonempty fibres; empty blocks carry a nonzero 1 × 1 scalar of rank 1 and k = 0 gives q = |C|² ≥ 0, so the statement specializes to the source
--   - reading: such a C cannot witness k-copy distillability at the endpoint → ¬ (q_k(−1/2, C) < 0); reason: a witness is a rank-≤2 C with q_k(α, C) < 0 (Proposition 2.2, Theorem 3.1 (3)), here at α = −1/2
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Theorem 8.3, p. 14

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Theorem 8.3, p. 14: "(Rank-two cores on at most two copy blocks). Let `C` be nonzero with
`rank C ≤ 2` and suppose it admits a factorization Equation (77). If every factor of rank two is
supported on a block of cardinality at most two, then `q_k(α, C) ≥ 0` for every `α ∈ [−1/2, 1]` (79).
In particular, such a `C` cannot witness k-copy distillability at the endpoint."

The partition is a block map (empty blocks allowed); "cannot witness … at the endpoint" is
`¬ q_k(−1/2, C) < 0`.
-/

open Matrix

namespace WernerNondistill

/-- **Theorem 8.3** (rank-two cores on at most two copy blocks). Let `C ≠ 0`, `rank C ≤ 2`,
`C = C_{B1} ⊗ ⋯ ⊗ C_{Bm}` over a block map, and suppose every factor of rank two sits on a block of at
most two copies. Then `q_k(α, C) ≥ 0` for every `α ∈ [−1/2, 1]`; in particular `q_k(−1/2, C)` is not
negative. -/
theorem theorem_8_3 (k : ℕ) {ι : Fin k → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (m : ℕ) (blk : Fin k → Fin m)
    (Cb : ∀ r : Fin m, Matrix (∀ i : {i // blk i = r}, ι i) (∀ i : {i // blk i = r}, ι i) ℂ)
    (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (hfac : C = blockTensor blk Cb) (hne : C ≠ 0)
    (hrank : C.rank ≤ 2)
    (hblk : ∀ r : Fin m, (Cb r).rank = 2 → Fintype.card {i // blk i = r} ≤ 2) :
    (∀ α : ℝ, -1 / 2 ≤ α → α ≤ 1 → 0 ≤ qForm α C) ∧ ¬ (qForm (-1 / 2) C < 0) := by sorry

end WernerNondistill
