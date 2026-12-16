-- Prove2me | Theorems.hex_75.hex_b8.Thm_P2M_ChowFormHeightComparison__CF_stArch_37d055f27fe5
-- name    : P2M_ChowFormHeightComparison__CF_stArch_37d055f27fe5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:21:56.718814+00:00
-- url     : https://prove2.me/theorems/75b8b262-7ad9-51da-8896-0e173b5eb068
-- title:
--   P2 M Chow Form Height Comparison  CF st Arch 37d055f27fe5: P2 M Chow Form Height Comparison  CF st Arch 37d055f27fe5
-- statement:
--   The P2 M Chow Form Height Comparison  CF st Arch 37d055f27fe5 construction uses the P2 M Chow Form Height Comparison  CF st Arch 37d055f27fe5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralOfLintegral.lean#L118-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralOfLintegral.lean#L118-L208

import Definitions.hex_f6.hex_4c.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesOfMemSupport
import Definitions.hex_b1.hex_60.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_DifferentiableOnSheet
import Definitions.hex_75.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFsLogSmul
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_e6.hex_41.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralOfLintegral
import Theorems.hex_7b.hex_be.Thm_P2M_GroundTheory_Heights__Heights_coordBall_mass_6af667653fce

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
open MeasureTheory Set Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GroundTheory.Heights₂.Heights (HermNorm coneBall fsLog coneIntegral coordBall_mass IsProjPrime)
open scoped ENNReal
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
open C

theorem P2M_ChowFormHeightComparison__CF_stArch_37d055f27fe5 (h1 : StPts) (h2 : StCharts) : StArch := by sorry

alias «ChowFormHeightComparison₂».«CF».«stArch» := P2M_ChowFormHeightComparison__CF_stArch_37d055f27fe5
