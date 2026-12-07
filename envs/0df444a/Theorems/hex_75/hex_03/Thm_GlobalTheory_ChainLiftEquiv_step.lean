-- Prove2me | Theorems.hex_75.hex_03.Thm_GlobalTheory_ChainLiftEquiv_step
-- name    : GlobalTheory.ChainLiftEquiv.step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:49:28.192193+00:00
-- url     : https://prove2.me/theorems/7503f635-37d2-54a0-9c04-c1c12fd843a3
-- title:
--   Chain Lift Equiv: step
-- statement:
--   The Chain Lift Equiv construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainCompositeLiftIntertwinesFiniteGroupActions.lean#L49-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainCompositeLiftIntertwinesFiniteGroupActions.lean#L49-L82

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_56.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftLowestKTypeCompatibility
import Definitions.hex_bf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActionPreservesPrincipalFlagMultiplic
import Definitions.hex_86.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftTranslateOfKernelFixed
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicitySpaceEqZeroOfApplyNonzeroTensorZero
import Definitions.hex_a4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersRamificationLevelPlaces
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_d8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExistStatement
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChainStatement
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastStepVectorLiftPairFlagLevelCharactersStatement
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainCompositeLiftIntertwinesFiniteGroupActions
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainLiftEquiv
variable {D : D7} {V W : HSp D} {S : D.what₂.Tau → SPar}

theorem GlobalTheory.ChainLiftEquiv.step (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (hθ : IsInfFam θ) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (hom : IsWeilDatumO ψ V W χS χT om)
    (M : DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ) {Ds : Type} [AddCommGroup Ds] [Module ℂ Ds]
    (pt : PolF D W.rank V.rank → (WO V W → ℂ)) (hpt : ∀ P, IsThetaFunO ψ V W (pt P))
    (It : PolF D W.rank V.rank →ₗ[ℂ] Ds →ₗ[ℂ] SmT M) (hIt : It ≠ 0)
    (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (hμ : μ.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (GQ V) 𝓕 μ)
    (hS : SchurMult θ M J χ μ 𝓕) (ν : Measure (GA D W)) (𝓖 : Set (GA D W))
    (CCs : Submodule ℂ (Ds →ₗ[ℂ] (GA D W → ℂ)))
    (hleft : ∀ (F : CCs) v, ∀ γ ∈ GQ W, ∀ h, (F : Ds →ₗ[ℂ] (GA D W → ℂ)) v (γ * h) = (F : Ds →ₗ[ℂ] (GA D W → ℂ)) v h)
    (io : CCs →ₗ[ℂ] MultT θ M J χ) (hio : Lift.IsIo ν 𝓖 (thetaKO om) pt It CCs (MultT θ M J χ) io)
    (k : GA D V) (k' : GA D W) (a a' : ℂ) (ha : a ≠ 0) (hk : ∀ P, om (k, k') (pt P) = (a⁻¹ * a') • pt P)
    (hsh : ∀ f : GA D W → ℂ, (∀ γ ∈ GQ W, ∀ h, f (γ * h) = f h) → IntegrableOn f 𝓖 ν →
      ∫ h in 𝓖, f (h * k') ∂ν = ∫ h in 𝓖, f h ∂ν)
    (htr : ∀ u : MultT θ M J χ, ∃ u' : MultT θ M J χ, ∀ v g,
      (u' : SmT M →ₗ[ℂ] (GA D V → ℂ)) v g = a * (u : SmT M →ₗ[ℂ] (GA D V → ℂ)) v (g * k))
    (F F' : CCs) (hF : ∀ v h, (F' : Ds →ₗ[ℂ] (GA D W → ℂ)) v h = a' * (F : Ds →ₗ[ℂ] (GA D W → ℂ)) v (h * k')) (v : SmT M)
    (g : GA D V) :
    (io F' : SmT M →ₗ[ℂ] (GA D V → ℂ)) v g = a * (io F : SmT M →ₗ[ℂ] (GA D V → ℂ)) v (g * k) := by sorry
