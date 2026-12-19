-- Prove2me | Theorems.hex_6a.hex_88.Thm_GlobalTheory_MixHt_arCalc_cycleHeights_of_analytic
-- name    : GlobalTheory.MixHt.arCalc_cycleHeights_of_analytic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:07:21.667417+00:00
-- url     : https://prove2.me/theorems/6a886272-bcac-5ab1-a5f4-765c376ef599
-- title:
--   Mix Ht: ar Calc cycle Heights of analytic
-- statement:
--   The Mix Ht construction uses the ar Calc cycle Heights of analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithIntersectionCalculusCycleHeightsOfAnalytic.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithIntersectionCalculusCycleHeightsOfAnalytic.lean#L13-L17

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormsOfArchimedeanStatementsStatement
import Definitions.hex_b3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionCalculusOfFormMixedProjection
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_1b.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionCalculusCycleHeightsOfAnalytic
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
open GlobalTheory GlobalTheory.MixHt

theorem GlobalTheory.MixHt.arCalc_cycleHeights_of_analytic :
    ArchInteg → ArchRecip → GlobalTheory.Published.ArCalc ∧ GlobalTheory.Published.CycleHeights := by sorry
