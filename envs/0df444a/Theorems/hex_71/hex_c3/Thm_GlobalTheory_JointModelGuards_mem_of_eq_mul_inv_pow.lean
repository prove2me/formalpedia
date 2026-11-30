-- Prove2me | Theorems.hex_71.hex_c3.Thm_GlobalTheory_JointModelGuards_mem_of_eq_mul_inv_pow
-- name    : GlobalTheory.JointModelGuards.mem_of_eq_mul_inv_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T02:46:22.180803+00:00
-- url     : https://prove2.me/theorems/71c3a881-8633-48b6-ae14-410d1f2f4de8
-- title:
--   Joint Model Guards: mem of eq mul inv pow
-- statement:
--   The Joint Model Guards construction uses the mem of eq mul inv pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/MemOfEqMulInvPow.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/MemOfEqMulInvPow.lean#L10-L14

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_79.hex_7a.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_MemOfEqMulInvPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.JointModelGuards
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.JointModelGuards.mem_of_eq_mul_inv_pow (W : ValuationSubring ℂ) {x a : ℂ} (ha : a ∈ W) (n : ℕ) (h : x = a * x⁻¹ ^ n) :
    x ∈ W := by sorry
