-- Prove2me | Theorems.hex_cf.hex_fc.Thm_GlobalTheory_ChernCalc_cInfAt_neg_log_normSq_ratVal
-- name    : GlobalTheory.ChernCalc.cInfAt_neg_log_normSq_ratVal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:01:10.612599+00:00
-- url     : https://prove2.me/theorems/cffcb379-8321-5465-b161-e0b53aef116b
-- title:
--   Chern Calc: c Inf At neg log norm Sq rat Val
-- statement:
--   The Chern Calc construction uses the c Inf At neg log norm Sq rat Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexPointsSmoothAtLogUnitAddGradedLength.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexPointsSmoothAtLogUnitAddGradedLength.lean#L33-L42

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_94.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlaggedBundleMetricSmoothUnitEtaleChartStatement
import Definitions.hex_49.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramLowerTriangularFactorGradedLengthSmooth
import Definitions.hex_5e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramLowerTriangularFactorPosDefPropertiesStatement
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_8b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsSmoothAtLogUnitAddGradedLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
open GlobalTheory GlobalTheory.ChernCalc

theorem GlobalTheory.ChernCalc.cInfAt_neg_log_normSq_ratVal {F : Type} [Field F] {X : Var F} {σ : F →+* ℂ} {y : CxPts X.str σ} {u : X.Fn}
    (hu : UnitAt (under y) u) : CInfAt (fun z => -Real.log (‖ratVal u z‖ ^ 2)) y := by sorry
