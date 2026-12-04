-- Prove2me | Theorems.hex_cf.hex_10.Thm_P2M_ChowFormHeightComparison__CF_C_volume_univ_zero_e6294ba7d0ad
-- name    : P2M_ChowFormHeightComparison__CF_C_volume_univ_zero_e6294ba7d0ad
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:21:47.199691+00:00
-- url     : https://prove2.me/theorems/cf10d5d9-864c-5cfa-b815-460bf5e324ed
-- title:
--   P2 M Chow Form Height Comparison  CF C volume univ zero e6294ba7d0ad: P2 M Chow Form Height Comparison  CF C volume univ zero e6294ba7d0ad
-- statement:
--   The P2 M Chow Form Height Comparison  CF C volume univ zero e6294ba7d0ad construction uses the P2 M Chow Form Height Comparison  CF C volume univ zero e6294ba7d0ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralOfLintegral.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralOfLintegral.lean#L67-L75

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
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C

theorem P2M_ChowFormHeightComparison__CF_C_volume_univ_zero_e6294ba7d0ad : (volume : Measure (V 0)) univ = 1 := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«volume_univ_zero» := P2M_ChowFormHeightComparison__CF_C_volume_univ_zero_e6294ba7d0ad
