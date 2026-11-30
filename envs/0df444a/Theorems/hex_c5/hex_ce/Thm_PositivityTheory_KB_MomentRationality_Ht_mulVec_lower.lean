-- Prove2me | Theorems.hex_c5.hex_ce.Thm_PositivityTheory_KB_MomentRationality_Ht_mulVec_lower
-- name    : PositivityTheory.KB.MomentRationality.Ht.mulVec_lower
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:23:53.485741+00:00
-- url     : https://prove2.me/theorems/c5cea5eb-f355-48e3-b9ca-662830169bf3
-- title:
--   Ht: mul Vec lower
-- statement:
--   The Ht construction uses the mul Vec lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SubLeSumAbsConsecutiveDiff.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SubLeSumAbsConsecutiveDiff.lean#L47-L54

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

theorem PositivityTheory.KB.MomentRationality.Ht.mulVec_lower {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : ∀ a b : Fin m, a < b → Q a b = 0) {z : Fin m → ℂ}
    {i : Fin m} (hz : ∀ j, j < i → z j = 0) : (Q *ᵥ z) i = Q i i * z i := by sorry
