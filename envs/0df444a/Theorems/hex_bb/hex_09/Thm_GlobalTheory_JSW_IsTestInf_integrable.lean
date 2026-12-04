-- Prove2me | Theorems.hex_bb.hex_09.Thm_GlobalTheory_JSW_IsTestInf_integrable
-- name    : GlobalTheory.JSW.IsTestInf.integrable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:49:04.139148+00:00
-- url     : https://prove2.me/theorems/bb095448-4ed2-5666-b08e-70d9c3ee7336
-- title:
--   Is Test Inf: integrable
-- statement:
--   The Is Test Inf construction uses the integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAddHaarMeasureVolumeLie.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAddHaarMeasureVolumeLie.lean#L72-L74

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.CuspRep

theorem GlobalTheory.JSW.IsTestInf.integrable {f : Lie E a → ℂ} (hf : IsTestInf f) {φ : GA E a → ℂ} (hφ : φ ∈ Sm E a) (g : GA E a) :
    Integrable fun x => f x * chart φ g x := by sorry
