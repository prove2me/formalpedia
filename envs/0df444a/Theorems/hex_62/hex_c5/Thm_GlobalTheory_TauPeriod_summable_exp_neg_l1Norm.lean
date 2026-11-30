-- Prove2me | Theorems.hex_62.hex_c5.Thm_GlobalTheory_TauPeriod_summable_exp_neg_l1Norm
-- name    : GlobalTheory.TauPeriod.summable_exp_neg_l1Norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:48.346256+00:00
-- url     : https://prove2.me/theorems/62c544f4-4e70-4ee5-bd60-9250e2a8bbd5
-- title:
--   Tau Period: summable exp neg l1 Norm
-- statement:
--   The Tau Period construction uses the summable exp neg l1 Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableExpNegL1Norm.lean#L55-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableExpNegL1Norm.lean#L55-L78

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod

theorem GlobalTheory.TauPeriod.summable_exp_neg_l1Norm {g : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable fun n : Fin g → ℤ => Real.exp (-c * l1 n) := by sorry
