-- Prove2me | Theorems.hex_a2.hex_8e.Thm_GlobalTheory_JSW_smoothInf_rt_fin
-- name    : GlobalTheory.JSW.smoothInf_rt_fin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:53:54.599702+00:00
-- url     : https://prove2.me/theorems/a28eb211-36a1-549f-b0f8-073e87df21c9
-- title:
--   JSW: smooth Inf rt fin
-- statement:
--   The JSW construction uses the smooth Inf rt fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAddHaarMeasureVolumeLie.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAddHaarMeasureVolumeLie.lean#L87-L89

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

theorem GlobalTheory.JSW.smoothInf_rt_fin (f : Lie E a → ℂ) (φ : GA E a → ℂ) (k : GL (Fin a) (Af E)) (g : GA E a) :
    smoothInf f (fun x => φ (x * finGL E a k)) g = smoothInf f φ (g * finGL E a k) := by sorry
