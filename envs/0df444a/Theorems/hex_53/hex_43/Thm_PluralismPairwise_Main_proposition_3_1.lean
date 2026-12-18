-- Prove2me | Theorems.hex_53.hex_43.Thm_PluralismPairwise_Main_proposition_3_1
-- name    : PluralismPairwise.Main.proposition_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:17.167715+00:00
-- url     : https://prove2.me/theorems/5343fa73-3dca-57e4-b68c-e1fd1d671f0a
-- title:
--   Proposition 3.1 — egalitarianism is inseparable (corrected: nondegenerate queries)
-- statement:
--   For the ordered-pair allocation task with at least three recipients, a finite item set, a full-support input distribution, and nonnegative benefits that are strictly positive exactly when recipient $i$ receives the item, the egalitarian utility is inseparable at every query comparing the two distinct feasible recipients.
--
--   Differences from the source:
--   - correction: the source says every local pairwise query, including $y=y'$ → Lean requires $y\ne y'$; reason: every projection gap is zero on a degenerate query, while the proof treats only distinct recipients
--   - encoding: the source output set is the two recipients named by the input → Lean uses a Boolean selecting the first or second named recipient; reason: this is a bijective encoding of every source instance
-- source:
--   arXiv:2607.02672v2, Proposition 3.1, p. 15 (PDF 16)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Proposition 3.1, p. 15 (PDF 16). Boolean output selects
one of the two recipients in the ordered input pair. -/
theorem proposition_3_1 {N K : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    [Fintype K] [DecidableEq K] (hN : 3 ≤ Fintype.card N)
    (D : AllocationInput N K → ℝ)
    (hDsum : ∑ x, D x = 1) (hDfull : ∀ x, 0 < D x)
    (v : N → AllocationInput N K → N → ℝ)
    (hvnonneg : ∀ i x y, 0 ≤ v i x y)
    (hvbenefit : ∀ i x y, (y = x.1.1 ∨ y = x.1.2.1) → (0 < v i x y ↔ y = i)) :
    ∀ q : Query (AllocationInput N K) (fun _ => Bool), q.y ≠ q.y' →
      InseparableAt (egalitarianAllocation D v) q := by sorry

end PluralismPairwise.Main
