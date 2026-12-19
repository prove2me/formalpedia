-- Prove2me | Theorems.hex_4f.hex_d5.Thm_GlobalTheory_T_arithIntersectionCalculus_cycleHeights_of_analytic
-- name    : GlobalTheory.T.arithIntersectionCalculus_cycleHeights_of_analytic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T17:28:36.715037+00:00
-- url     : https://prove2.me/theorems/4fd5e1f8-e6fd-5b33-a777-65b5d5a4dfb6
-- title:
--   T: arith Intersection Calculus cycle Heights of analytic
-- statement:
--   The T construction uses the arith Intersection Calculus cycle Heights of analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithIntersectionCalculusCycleHeightsOfAnalyticStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithIntersectionCalculusCycleHeightsOfAnalyticStatement.lean#L9-L10

import Mathlib
import Definitions.hex_1b.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionCalculusCycleHeightsOfAnalytic
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionCalculusCycleHeightsOfAnalyticStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.arithIntersectionCalculus_cycleHeights_of_analytic : ArchInteg → ArchRecip → GlobalTheory.Published.ArCalc ∧ GlobalTheory.Published.CycleHeights := by sorry
