-- Prove2me | Theorems.hex_5a.hex_42.Thm_GlobalTheory_ChainEquiv_step
-- name    : GlobalTheory.ChainEquiv.step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:29:20.03097+00:00
-- url     : https://prove2.me/theorems/5a420256-d13c-5a68-ad69-66a16ab24831
-- title:
--   Chain Equiv: step
-- statement:
--   The Chain Equiv construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LiftSchurMultiplierCompatibility.lean#L116-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LiftSchurMultiplierCompatibility.lean#L116-L164

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_bf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActionPreservesPrincipalFlagMultiplic
import Definitions.hex_86.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftTranslateOfKernelFixed
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicitySpaceEqZeroOfApplyNonzeroTensorZero
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_bb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKORatLeftAndEigenRight
import Definitions.hex_49.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarMapMulRightOfMemCompactSubgroup
import Definitions.hex_79.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FundamentalDomainSetIntegralMulRight
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionEqZeroOfNoLift
import Definitions.hex_d8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExistStatement
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChainStatement
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastStepVectorLiftPairFlagLevelCharactersStatement
import Definitions.hex_17.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftSchurMultiplierCompatibility
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainEquiv
variable {D : D7}

theorem GlobalTheory.ChainEquiv.step {S T : HSp D} {Sp : D.what₂.Tau → SPar} (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (hθ : IsInfFam θ)
    (χS χT : (AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (hom : IsWeilDatumO ψ S T χS χT om)
    (sS BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ)
    (f : WO S T → ℂ) (hpt : ∀ P, IsThetaFunO ψ S T (pureTensorO ψ θ S T sS sT BS BT f P))
    (M : DSModel S Sp) (β : GL (Fin S.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ S.rank) (hL : flag1L L = L)
    (μ : Measure (GA D S)) (hμ : μ.IsHaarMeasure) (𝓔 : Set (GA D S)) (h𝓔 : IsFundamentalDomain (GQ S) 𝓔 μ)
    (hS : SchurMult θ M (levS S β L) (levChi S β L) μ 𝓔)
    {Ds : Type} [AddCommGroup Ds] [Module ℂ Ds] (It : PolF D T.rank S.rank →ₗ[ℂ] Ds →ₗ[ℂ] SmT M) (hIt : It ≠ 0)
    (CC : Submodule ℂ (Ds →ₗ[ℂ] (GA D T → ℂ)))
    (hCC : ∀ F : CC, ∀ v, ∀ γ ∈ GQ T, ∀ g, (F : Ds →ₗ[ℂ] (GA D T → ℂ)) v (γ * g) = (F : Ds →ₗ[ℂ] (GA D T → ℂ)) v g)
    (β' : GL (Fin T.rank) (Lev.EAf D)) (L' : LevDat D.host.E ℂ T.rank)
    (ν : Measure (GA D T)) (hν : ν.IsHaarMeasure) (𝓕 : Set (GA D T)) (h𝓕 : IsFundamentalDomain (GQ T) 𝓕 ν)
    (io : CC →ₗ[ℂ] MultT θ M (levS S β L) (levChi S β L))
    (hio : Lift.IsIo ν 𝓕 (thetaKO om) (pureTensorO ψ θ S T sS sT BS BT f) It CC _ io)
    (g0 : G0 L.Pg L.r) (κ : GA D S) (hκ : IsLevelLift S β L g0 κ) (g0' : G0 L'.Pg L'.r) (κ' : GA D T)
    (hκ' : IsLevelLift T β' L' g0' κ') (a' : ℂ) (hf : (levChi S β (flagL L) κ)⁻¹ • om (κ, κ') f = a' • f)
    (F F' : CC) (hF : ∀ v h, (F' : Ds →ₗ[ℂ] (GA D T → ℂ)) v h = a' * (F : Ds →ₗ[ℂ] (GA D T → ℂ)) v (h * κ'))
    (v : SmT M) (g : GA D S) :
    (io F' : SmT M →ₗ[ℂ] (GA D S → ℂ)) v g = (levChi S β (flagL L) κ)⁻¹ * (io F : SmT M →ₗ[ℂ] (GA D S → ℂ)) v (g * κ) := by sorry
