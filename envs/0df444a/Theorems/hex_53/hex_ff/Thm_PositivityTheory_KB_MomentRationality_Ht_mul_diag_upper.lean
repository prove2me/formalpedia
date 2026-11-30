-- Prove2me | Theorems.hex_53.hex_ff.Thm_PositivityTheory_KB_MomentRationality_Ht_mul_diag_upper
-- name    : PositivityTheory.KB.MomentRationality.Ht.mul_diag_upper
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:27:56.498082+00:00
-- url     : https://prove2.me/theorems/53ffcee5-b42f-5684-a187-2e078ce467f0
-- title:
--   Ht: mul diag upper
-- statement:
--   The Ht construction uses the mul diag upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SubLeSumAbsConsecutiveDiff.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SubLeSumAbsConsecutiveDiff.lean#L56-L63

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

theorem PositivityTheory.KB.MomentRationality.Ht.mul_diag_upper {A B : Matrix (Fin m) (Fin m) ℂ} (hA : A.BlockTriangular id) (hB : B.BlockTriangular id)
    (i : Fin m) : (A * B) i i = A i i * B i i := by sorry
