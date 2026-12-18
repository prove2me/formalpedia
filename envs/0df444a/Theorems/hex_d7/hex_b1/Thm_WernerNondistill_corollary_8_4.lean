-- Prove2me | Theorems.hex_d7.hex_b1.Thm_WernerNondistill_corollary_8_4
-- name    : WernerNondistill.corollary_8_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:05.194207+00:00
-- url     : https://prove2.me/theorems/d7b1d5b6-e172-5430-a3fd-6ec8c0724ba9
-- title:
--   Corollary 8.4 — a negative rank-two endpoint witness admits no all-rank-one factorization and none localizing its rank-two factor to ≤ 2 copies
-- statement:
--   Let $C\in L(H_1\otimes\cdots\otimes H_k)$ have rank two with $q_k(-\frac12,C)<0$. Then for every block decomposition $C=C_{B_1}\otimes\cdots\otimes C_{B_m}$: not all factors have rank at most one, and no factor of rank two is supported on a block of at most two copies.
--
--   Differences from the source:
--   - generalization: tensor decompositions over partitions of [k] → decompositions over block maps (empty blocks allowed); reason: a partition is a block map with nonempty fibres; the conclusion over more decompositions implies the source's
--   - encoding: rank-one factors → factors of rank at most one; reason: a rank-zero factor makes C = 0, impossible for rank C = 2
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Corollary 8.4, p. 15

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Corollary 8.4, p. 15: "(Copy-irreducibility of a possible counterexample). If
`q_k(−1/2, C) < 0` for some rank-two `C`, then no tensor decomposition of `C` consists entirely of
rank-one factors or localizes its unique possible rank-two factor to one or two copy blocks."
-/

open Matrix

namespace WernerNondistill

/-- **Corollary 8.4.** If `C` has rank two and `q_k(−1/2, C) < 0`, then in every block tensor
decomposition `C = C_{B1} ⊗ ⋯ ⊗ C_{Bm}` some factor has rank at least two, and no factor of rank two
sits on a block of at most two copies. -/
theorem corollary_8_4 (k : ℕ) {ι : Fin k → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (hrank : C.rank = 2) (hneg : qForm (-1 / 2) C < 0) :
    ∀ (m : ℕ) (blk : Fin k → Fin m)
      (Cb : ∀ r : Fin m, Matrix (∀ i : {i // blk i = r}, ι i) (∀ i : {i // blk i = r}, ι i) ℂ),
      C = blockTensor blk Cb →
        ¬ (∀ r, (Cb r).rank ≤ 1) ∧
          ¬ (∃ r, (Cb r).rank = 2 ∧ Fintype.card {i // blk i = r} ≤ 2) := by sorry

end WernerNondistill
