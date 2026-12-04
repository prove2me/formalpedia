-- Prove2me | Theorems.hex_ad.hex_e9.Thm_GlobalTheory_JSW_RapidModel_plGL_injective
-- name    : GlobalTheory.JSW.RapidModel.plGL_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:50:42.345635+00:00
-- url     : https://prove2.me/theorems/ade9d2af-6f0f-5f33-b9de-6c2510f54d82
-- title:
--   Rapid Model: pl GL injective
-- statement:
--   The Rapid Model construction uses the pl GL injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KerInfIntegrableOfMemRspan.lean#L193-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KerInfIntegrableOfMemRspan.lean#L193-L196

import Mathlib
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
import Definitions.hex_06.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerInfIntegrableOfMemRspan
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
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.RapidModel
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.RapidModel.plGL_injective (w : InfinitePlace E) : Function.Injective (plGL (a := a) w) := by sorry
