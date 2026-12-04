-- Prove2me | Theorems.hex_75.hex_30.Thm_GlobalTheory_T_comparison_of_inputs_avoidance
-- name    : GlobalTheory.T.comparison_of_inputs_avoidance
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:35:12.304148+00:00
-- url     : https://prove2.me/theorems/7530df48-ca8e-5360-8c1f-71c3ed2435d1
-- title:
--   T: comparison of inputs avoidance
-- statement:
--   The T construction uses the comparison of inputs avoidance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComparisonOfInputsAvoidanceStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComparisonOfInputsAvoidanceStatement.lean#L9-L10

import Mathlib
import Definitions.hex_55.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComparisonOfInputsAvoidance
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_bf.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComparisonOfInputsAvoidanceStatement
import Theorems.hex_72.hex_5f.Thm_GlobalTheory_CompanionTheory_Relay_comparison_of_inputs_avoidance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.comparison_of_inputs_avoidance : Inputs → AvoidStatement → ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → CmpSt := by sorry
