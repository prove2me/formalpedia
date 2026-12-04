-- Prove2me | Theorems.hex_86.hex_d8.Thm_GlobalTheory_JSW_exists_smoothInf_ne_zero
-- name    : GlobalTheory.JSW.exists_smoothInf_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:53:28.603171+00:00
-- url     : https://prove2.me/theorems/86d8b4b8-24bc-5822-a400-a48810fde117
-- title:
--   JSW: exists smooth Inf ne zero
-- statement:
--   The JSW construction uses the exists smooth Inf ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAddHaarMeasureVolumeLie.lean#L95-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAddHaarMeasureVolumeLie.lean#L95-L115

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

theorem GlobalTheory.JSW.exists_smoothInf_ne_zero {φ : GA E a → ℂ} (hφ : φ ∈ Sm E a) {g : GA E a} (hg : φ g ≠ 0) :
    ∃ f : Lie E a → ℂ, IsTestInf f ∧ smoothInf f φ g ≠ 0 := by sorry
