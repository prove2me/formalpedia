-- Prove2me | Theorems.hex_58.hex_b3.Thm_GlobalTheory_DownLift_GenTwist_step_of_shape
-- name    : GlobalTheory.DownLift.GenTwist.step_of_shape
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:01:56.354936+00:00
-- url     : https://prove2.me/theorems/58b3c3fb-769c-5887-8d48-054d5a0e4d1d
-- title:
--   Gen Twist: step of shape
-- statement:
--   The Gen Twist construction uses the step of shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalGenerationThetaFunctionsTwistPlace.lean#L136-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalGenerationThetaFunctionsTwistPlace.lean#L136-L166

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaCoefficientIsSchwartzBruhatUniformSplitStatement
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceInvariantFormsSeparateThetaFunctionsStatement
import Definitions.hex_15.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalTranslatesSpanPrescribedCoefficientStatement
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanTranslatesConjugateHalfTwistPlaceStatement
import Definitions.hex_4a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionMemSpanOfCoefficientSpanStatement
import Definitions.hex_66.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaShapeRelationDropSplitPlaceStatement
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProductDatumThetaHasShapeAdjointPlaceStatement
import Definitions.hex_21.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalHeisenbergSpanPreservesTypeRelationsStatement
import Definitions.hex_77.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelChar
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_0e.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnderEqOfConj
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlacesThetaFunctionFixedVectorShape
import Definitions.hex_cf.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGenerationThetaFunctionsTwistPlace
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenTwist
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.DownLift.GenTwist.step_of_shape (R : RealDat D A Ks) (hW : R.thP_ωP) (i : Fin D.R.m) (t : T)
    {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))} {v : HeightOneSpectrum (𝓞 D.host.F)} (hv : v ∈ Sb)
    {ε : AF D.host.F} {a : AE D} (ha : IsSplitIdem D a) (hε : IsPlaceIdem D v ε)
    (hae : a + cA D a = algebraMap (AF D.host.F) (AE D) ε)
    {ΛS : Submodule (𝓞 D.host.E) (Fin (Vc D i).rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin (Wc D i).rank → D.host.E)} (dS : IsSelfDualC (Vc D i) ΛS)
    (dT : IsSelfDualC (Wc D i) ΛT) (hth : IsThetaFunO R.ψ (Vc D i) (Wc D i) (R.vP i t))
    {Φ f : WO (Vc D i) (Wc D i) → ℂ} (hΦ : IsSBHalf a (latH (Vc D i) (Wc D i) ΛS ΛT) Φ)
    (hs : HasShape R.ψ (Vc D i) (Wc D i) a Φ (R.vP i t)) (hT : TypeIn R i t Sb f) (hC : CleanIn R i t Sb f)
    (hL : LikeOff R i t Sb f)
    (hsp : ∀ ℓ, InvForm R.ψ (Vc D i) (Wc D i) a ℓ →
      coef R.ψ (Vc D i) (Wc D i) a ℓ f ∈ Submodule.span ℂ (translT (Vc D i) (Wc D i) a Φ)) :
    f ∈ Submodule.span ℂ (StepGen R i t (dropPl Sb v)) := by sorry
