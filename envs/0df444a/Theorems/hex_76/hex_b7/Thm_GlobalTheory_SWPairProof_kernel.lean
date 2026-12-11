-- Prove2me | Theorems.hex_76.hex_b7.Thm_GlobalTheory_SWPairProof_kernel
-- name    : GlobalTheory.SWPairProof.kernel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T06:17:50.687018+00:00
-- url     : https://prove2.me/theorems/76b7e36b-42dd-5aad-bb30-3d89738a6b2b
-- title:
--   SWPair Proof: kernel
-- statement:
--   The SWPair Proof construction uses the kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SwSection.lean#L33-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SwSection.lean#L33-L69

import Mathlib
import Definitions.hex_dc.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntegrandPeriodic
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_24.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SiegelWeilAnisotropicUnitary
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
import Definitions.hex_b5.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingMapThetaIdentityAnyWeilData
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjWeilDatumViaAdjointExchangedPair
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_d5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuotVolumeNeZeroNeTop
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_ea.hex_11.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DblVacAtInhabited
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_4f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DblApply
import Definitions.hex_86.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalSourceActsOnOrientedThetaBySubstitutionStatement
import Definitions.hex_e7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubledLagrangianTermFrameIndependentStatement
import Definitions.hex_8d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelEisensteinDoubledThetaTermsEqLagrangianIntStatement
import Definitions.hex_fe.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SwSection
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SWPairProof
open GlobalTheory.RawLift
variable {D : D7}

theorem GlobalTheory.SWPairProof.kernel : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (χV χW : (AE D)ˣ →* Circle)
    (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)), IsWeilDatumO ψ V W χV χW om →
    ∃ omh : GA D (GlobalTheory.Doubling.dblSp W) × GA D V →* Module.End ℂ (WO (GlobalTheory.Doubling.dblSp W) V → ℂ),
      IsWeilDatumO ψ (GlobalTheory.Doubling.dblSp W) V 1 χV omh ∧
      ∀ f₁ f₂, IsThetaFunO ψ V W f₁ → IsThetaFunO ψ V W f₂ → IsThetaFunO ψ (GlobalTheory.Doubling.dblSp W) V (dbl V W f₁ f₂) ∧
        ∀ h, thetaKO omh 1 h (dbl V W f₁ f₂) = thetaKO om h 1 f₁ * star (thetaKO om h 1 f₂) := by sorry
