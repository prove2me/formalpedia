-- Prove2me | Theorems.hex_bd.hex_f1.Thm_P2M_ChowFormHeightComparison__CF_C_pointOf_euc_26852d72ad34
-- name    : P2M_ChowFormHeightComparison__CF_C_pointOf_euc_26852d72ad34
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:44:21.357981+00:00
-- url     : https://prove2.me/theorems/bdf19104-24fc-5ea0-920a-2aee116cb560
-- title:
--   P2 M Chow Form Height Comparison  CF C point Of euc 26852d72ad34: P2 M Chow Form Height Comparison  CF C point Of euc 26852d72ad34
-- statement:
--   The P2 M Chow Form Height Comparison  CF C point Of euc 26852d72ad34 construction uses the P2 M Chow Form Height Comparison  CF C point Of euc 26852d72ad34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/DifferentiableOnSheet.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/DifferentiableOnSheet.lean#L29-L31

import Definitions.hex_97.hex_68.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralBallPow
import Definitions.hex_43.hex_0a.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_EvaluationGenEqZero
import Definitions.hex_db.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ConeBall
import Definitions.hex_85.hex_f5.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxE
import Definitions.hex_b1.hex_60.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_DifferentiableOnSheet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open MeasureTheory Set Filter Topology Matrix GlobalTheory.ChartGlue
open ReciprocityTheory.L2DbarEstimates (V cHess)
open GroundTheory.Heights₂.Heights (HermNorm coneBall)
open scoped ENNReal ContDiff
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
variable {R : Type} [CommRing R] {m e : ℕ}

theorem P2M_ChowFormHeightComparison__CF_C_pointOf_euc_26852d72ad34 (h : HermNorm m) (x : Fin m → ℂ) : h.pointOf (euc h x) = x := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«pointOf_euc» := P2M_ChowFormHeightComparison__CF_C_pointOf_euc_26852d72ad34
