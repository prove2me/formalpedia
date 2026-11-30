-- Prove2me | Theorems.hex_a3.hex_85.Thm_GlobalTheory_SeqCx_OneTermEnd_slicePr_hbd
-- name    : GlobalTheory.SeqCx.OneTermEnd.slicePr_hbd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:37:20.254469+00:00
-- url     : https://prove2.me/theorems/a3850ebb-bfe6-51ad-b445-e10c95d1b608
-- title:
--   One Term End: slice Pr hbd
-- statement:
--   The One Term End construction uses the slice Pr hbd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsBdOfVbdEqOfOneTermCycle.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsBdOfVbdEqOfOneTermCycle.lean#L39-L50

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_d7.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsBdOfVbdEqOfOneTermCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.OneTermEnd
open GlobalTheory.SeqCx
open Classical

theorem GlobalTheory.SeqCx.OneTermEnd.slicePr_hbd (V W : Type) (w : List W) :
    (slicePr V W w).comp (hbd V W) = (bd V).comp (slicePr V W w) := by sorry
