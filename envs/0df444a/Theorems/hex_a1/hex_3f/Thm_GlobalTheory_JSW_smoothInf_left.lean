-- Prove2me | Theorems.hex_a1.hex_3f.Thm_GlobalTheory_JSW_smoothInf_left
-- name    : GlobalTheory.JSW.smoothInf_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:05:33.229588+00:00
-- url     : https://prove2.me/theorems/a13f3592-1805-52bf-b744-44d17e3f66de
-- title:
--   JSW: smooth Inf left
-- statement:
--   The JSW construction uses the smooth Inf left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAddHaarMeasureVolumeLie.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAddHaarMeasureVolumeLie.lean#L83-L85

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

theorem GlobalTheory.JSW.smoothInf_left (f : Lie E a → ℂ) (φ : GA E a → ℂ) (γ g : GA E a) :
    smoothInf f (fun x => φ (γ * x)) g = smoothInf f φ (γ * g) := by sorry
