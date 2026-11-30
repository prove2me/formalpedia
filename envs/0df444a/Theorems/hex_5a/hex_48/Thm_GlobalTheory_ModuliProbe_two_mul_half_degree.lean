-- Prove2me | Theorems.hex_5a.hex_48.Thm_GlobalTheory_ModuliProbe_two_mul_half_degree
-- name    : GlobalTheory.ModuliProbe.two_mul_half_degree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:17:26.274066+00:00
-- url     : https://prove2.me/theorems/5a4888aa-615e-497f-a90b-0dc4573cd7b7
-- title:
--   Moduli Probe: two mul half degree
-- statement:
--   The Moduli Probe construction uses the two mul half degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/ModuliNonemptyOfObj.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/ModuliNonemptyOfObj.lean#L18-L22

import Mathlib
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ModuliNonemptyOfObj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ModuliProbe
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.ModuliProbe.two_mul_half_degree : 2 * (Module.finrank ℚ E / 2) = Module.finrank ℚ E := by sorry
