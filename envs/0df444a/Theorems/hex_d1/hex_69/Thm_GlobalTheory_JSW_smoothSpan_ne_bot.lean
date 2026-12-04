-- Prove2me | Theorems.hex_d1.hex_69.Thm_GlobalTheory_JSW_smoothSpan_ne_bot
-- name    : GlobalTheory.JSW.smoothSpan_ne_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:53:51.05799+00:00
-- url     : https://prove2.me/theorems/d1695ffc-deae-5cd6-8a09-37e34ce2998b
-- title:
--   JSW: smooth Span ne bot
-- statement:
--   The JSW construction uses the smooth Span ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAddHaarMeasureVolumeLie.lean#L117-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAddHaarMeasureVolumeLie.lean#L117-L127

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

theorem GlobalTheory.JSW.smoothSpan_ne_bot (π : CuspSub E a) : smoothSpan π ≠ ⊥ := by sorry
