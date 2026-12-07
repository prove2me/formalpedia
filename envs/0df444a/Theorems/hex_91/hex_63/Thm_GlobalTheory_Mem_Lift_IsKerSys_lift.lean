-- Prove2me | Theorems.hex_91.hex_63.Thm_GlobalTheory_Mem_Lift_IsKerSys_lift
-- name    : GlobalTheory.Mem.Lift.IsKerSys.lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:18:52.826212+00:00
-- url     : https://prove2.me/theorems/91636c7b-1a8f-56d6-8081-5b2f2f8ff2ca
-- title:
--   Is Ker Sys: lift
-- statement:
--   The Is Ker Sys construction uses the lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ToTWsmallZero.lean#L34-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ToTWsmallZero.lean#L34-L76

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_b4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenKer
import Definitions.hex_e1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoordSymm
import Definitions.hex_d4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrientedWeilDatumOfAdelicWeilRepThetaStatement
import Definitions.hex_3b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdjoinGelfandInvariantsDualPairEqStatement
import Definitions.hex_2c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlRelOfCanonicalCommutationRelationsStatement
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivativesStatement
import Definitions.hex_0c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicHeightGrowthOfCosetGrowthUnitaryPairStatement
import Definitions.hex_0a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothCuspFormMemUnitaryRapidDecayFormsStatement
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandInvariantsActKernelFamilyShiftedStatement
import Definitions.hex_bf.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLiftConvergesContinuousGrowthDerivStatement
import Definitions.hex_f2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenLevelFixingThetaFunctionStatement
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelLiftGelfandInvariantFiniteOfFiniteStatement
import Definitions.hex_d4.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilRepThetaFunctionPolynomialGrowthRealPointsStatement
import Definitions.hex_f0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebraStatement
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToTWsmallZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift
variable {D : D7} {θ : InfF D}

theorem GlobalTheory.Mem.Lift.IsKerSys.lift (hP : GlobalTheory.Published.CuspRapidDecay) (hθ : IsInfFam θ) {V W : HSp D} {M : Type} [AddCommGroup M]
    [Module ℂ M] {κ : M →ₗ[ℂ] (GA D V → GA D W → ℂ)} (hκ : IsKerSys θ V W κ) {μ : Measure (GA D V)}
    {𝓕 : Set (GA D V)} (hq : IsQuot V μ 𝓕) {F : GA D V → ℂ} (hF : IsCuspForm θ V F) (f : M) :
    (∀ h, IntegrableOn (fun g => κ f g h * F g) 𝓕 μ) ∧ IsAutFunSm θ W fun h => ∫ g in 𝓕, κ f g h * F g ∂μ := by sorry
