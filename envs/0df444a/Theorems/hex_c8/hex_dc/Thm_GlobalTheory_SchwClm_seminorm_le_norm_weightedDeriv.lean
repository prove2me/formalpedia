-- Prove2me | Theorems.hex_c8.hex_dc.Thm_GlobalTheory_SchwClm_seminorm_le_norm_weightedDeriv
-- name    : GlobalTheory.SchwClm.seminorm_le_norm_weightedDeriv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:06:02.493104+00:00
-- url     : https://prove2.me/theorems/c8dc5940-eea5-4a9b-abd7-bef2c1a6fa21
-- title:
--   Schw Clm: seminorm le norm weighted Deriv
-- statement:
--   The Schw Clm construction uses the seminorm le norm weighted Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralEqOfDerivs.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralEqOfDerivs.lean#L32-L37

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_ad.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwClm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.SchwClm.seminorm_le_norm_weightedDeriv (k n : ℕ) (f : SchwartzMap V ℂ) :
    SchwartzMap.seminorm ℂ k n f ≤ ‖weightedDeriv k n f‖ := by sorry
