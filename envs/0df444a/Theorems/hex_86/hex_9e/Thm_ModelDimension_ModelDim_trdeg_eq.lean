-- Prove2me | Theorems.hex_86.hex_9e.Thm_ModelDimension_ModelDim_trdeg_eq
-- name    : ModelDimension.ModelDim.trdeg_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:55:34.490064+00:00
-- url     : https://prove2.me/theorems/869e8dcd-bad6-5370-8ae8-deba27776c2a
-- title:
--   Model Dim: trdeg eq
-- statement:
--   The Model Dim construction uses the trdeg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/KrullDimension/TopologicalKrullDimModel.lean#L60-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/KrullDimension/TopologicalKrullDimModel.lean#L60-L106

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_ee.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimConeImageOfBirationalLinearSystem
import Definitions.hex_e9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegrality
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_32.hex_b0.Def_CompanionTheory_AutomorphicTheory_KrullDimension_TopologicalKrullDimModel
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory AlgebraicGeometry MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompHt
open ModelDimension ModelDimension.ModelDim

theorem ModelDimension.ModelDim.trdeg_eq {K V Ω : Type} [Field K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω]
    (ev : V →ₗ[K] Ω) (hg : GlobalTheory.DegVal.GenRatios ev) {d : ℕ} (hd : 0 < imageDeg ev d) :
    Algebra.trdeg K Ω = d := by sorry
