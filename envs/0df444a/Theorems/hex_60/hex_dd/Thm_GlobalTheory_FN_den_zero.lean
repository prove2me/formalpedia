-- Prove2me | Theorems.hex_60.hex_dd.Thm_GlobalTheory_FN_den_zero
-- name    : GlobalTheory.FN.den_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:57:52.233747+00:00
-- url     : https://prove2.me/theorems/60ddeff5-5703-5ba2-acc5-db89b002f98e
-- title:
--   FN: den zero
-- statement:
--   The FN construction uses the den zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemRingOfInR.lean#L71-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemRingOfInR.lean#L71-L71

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_86.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExpUpper
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.QFam GlobalTheory.KZ
open ReciprocityTheory.ChartRestriction.L1 (DD jT)
open GlobalTheory GlobalTheory.FN
attribute [instance] Frac.fld Frac.alg

theorem GlobalTheory.FN.den_zero {Ω : Type} [Field Ω] : Den (0 : HahnSeries ℚ Ω) := by sorry
