-- Prove2me | Theorems.hex_d3.hex_32.Thm_P2M_ChowFormHeightComparison__CF_C_map_notMem_f96d155ae7e8
-- name    : P2M_ChowFormHeightComparison__CF_C_map_notMem_f96d155ae7e8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:21:30.028379+00:00
-- url     : https://prove2.me/theorems/d332b3c5-14bf-5781-8070-ca9401772c43
-- title:
--   P2 M Chow Form Height Comparison  CF C map not Mem f96d155ae7e8: P2 M Chow Form Height Comparison  CF C map not Mem f96d155ae7e8
-- statement:
--   The P2 M Chow Form Height Comparison  CF C map not Mem f96d155ae7e8 construction uses the P2 M Chow Form Height Comparison  CF C map not Mem f96d155ae7e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralOfLintegral.lean#L41-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralOfLintegral.lean#L41-L65

import Definitions.hex_f6.hex_4c.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesOfMemSupport
import Definitions.hex_b1.hex_60.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_DifferentiableOnSheet
import Definitions.hex_75.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFsLogSmul
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_e6.hex_41.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralOfLintegral
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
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

theorem P2M_ChowFormHeightComparison__CF_C_map_notMem_f96d155ae7e8 {K : Type} [Field K] [NumberField K] {m : ℕ} {P : Ideal (MvPolynomial (Fin m) (𝓞 K))}
    (hP : P.IsPrime) (hI : P.map (MvPolynomial.map (algebraMap (𝓞 K) K)) ≠ ⊤) {q : MvPolynomial (Fin m) (𝓞 K)}
    (hq : q ∉ P) : MvPolynomial.map (algebraMap (𝓞 K) K) q ∉ P.map (MvPolynomial.map (algebraMap (𝓞 K) K)) := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«map_notMem» := P2M_ChowFormHeightComparison__CF_C_map_notMem_f96d155ae7e8
