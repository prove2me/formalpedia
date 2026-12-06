-- Prove2me | Theorems.hex_4f.hex_c0.Thm_GlobalTheory_KerLaw_core
-- name    : GlobalTheory.KerLaw.core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:51:12.489572+00:00
-- url     : https://prove2.me/theorems/4fc0fb08-0798-5051-9f8a-2e6c52351d11
-- title:
--   Ker Law: core
-- statement:
--   The Ker Law construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThCLeftStab.lean#L284-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThCLeftStab.lean#L284-L321

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_59.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRepsEquiv
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedFamilySatisfiesEquivarianceLaws
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Definitions.hex_dd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilOThZeroTriv
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_d1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoSelfDualAndPeriodLatticesAgree
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocPAAAndPrimesNe
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSdLatTwOExpS
import Definitions.hex_00.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThCLeftStab
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_d1.hex_6b.Thm_P2M_GlobalTheory_FourthRootStd_h__b075c7be4d2f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H NumberField IsDedekindDomain Classical
open GlobalTheory.MomT GlobalTheory.MomT.CocInt GlobalTheory.ThetaMove
noncomputable section
open GlobalTheory GlobalTheory.KerLaw
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}

theorem GlobalTheory.KerLaw.core (hconj : ∀ τ x, X.embC A.σ₀ τ (star x) = starRingEnd ℂ (X.embC A.σ₀ τ x)) (hδ : A.δ ≠ 0) [Nonempty X.Tau]
    {SS : Finset (HeightOneSpectrum (𝓞 X.E))} {c : ℕ} (hc : 0 < c) (hSS : ∀ P ∈ SS, conjPrime₂ P ∉ SS)
    (hAA : ∀ P ∈ SS, A.AA ≤ localization₂ P.asIdeal (1 : Submodule (𝓞 X.E) X.E))
    (hΛ : IsSemiChar (HV A.sc) (lam A N N') (alV A.d A.sc)) (hfg : (lam A N N').FG) {θ : VCx X.Tau a b → ℂ}
    (hθ : θ ∈ fixedBy (HV A.sc) (alV A.d A.sc) (lam A N N')) {Ξ : HomE X.E a b → ℂ}
    (hΞ : ∀ x, ∀ z ∈ mulLat c (homAt SS N N'), Ξ (x + z) = Ξ x) (γ : UF X.E b) (hγ : gmap γ.1 N' = N')
    (tθ : ∀ z, θ (leftE A a γ.1 z) = θ z) {k : ℂ} (hk : ∀ x, Ξ (γ.1.toLinearMap ∘ₗ x) = k * Ξ x) (z : VCx X.Tau a b) :
    thC (X.embC A.σ₀) A.δ A.d A.sc A.AA SS N N' c Ξ θ (leftE A a γ.1 z) =
      k * thC (X.embC A.σ₀) A.δ A.d A.sc A.AA SS N N' c Ξ θ z := by sorry
