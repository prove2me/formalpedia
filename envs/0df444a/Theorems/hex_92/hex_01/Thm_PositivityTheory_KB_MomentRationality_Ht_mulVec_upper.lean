-- Prove2me | Theorems.hex_92.hex_01.Thm_PositivityTheory_KB_MomentRationality_Ht_mulVec_upper
-- name    : PositivityTheory.KB.MomentRationality.Ht.mulVec_upper
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:23:50.838732+00:00
-- url     : https://prove2.me/theorems/9201f5ac-f439-4dfe-aecd-7217d511fa6a
-- title:
--   Ht: mul Vec upper
-- statement:
--   The Ht construction uses the mul Vec upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SubLeSumAbsConsecutiveDiff.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SubLeSumAbsConsecutiveDiff.lean#L38-L45

import Mathlib
import Definitions.hex_33.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SubLeSumAbsConsecutiveDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Ht
variable {m : ℕ}

theorem PositivityTheory.KB.MomentRationality.Ht.mulVec_upper {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : Q.BlockTriangular id) {z : Fin m → ℂ}
    {i : Fin m} (hz : ∀ j, i < j → z j = 0) : (Q *ᵥ z) i = Q i i * z i := by sorry
