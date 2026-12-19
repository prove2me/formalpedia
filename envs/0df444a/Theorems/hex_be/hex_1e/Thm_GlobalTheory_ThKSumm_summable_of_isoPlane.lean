-- Prove2me | Theorems.hex_be.hex_1e.Thm_GlobalTheory_ThKSumm_summable_of_isoPlane
-- name    : GlobalTheory.ThKSumm.summable_of_isoPlane
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:29:49.117097+00:00
-- url     : https://prove2.me/theorems/be1e8bdb-a7b1-550b-a248-b966cbc4cda7
-- title:
--   Th KSumm: summable of iso Plane
-- statement:
--   The Th KSumm construction uses the summable of iso Plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIntertwinerDoubleRestrictionPair.lean#L112-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIntertwinerDoubleRestrictionPair.lean#L112-L127

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerDoubleRestrictionStatement
import Definitions.hex_94.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionCharacterStatement
import Definitions.hex_9a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentQuotientUnitVolumeStatement
import Definitions.hex_c8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerDoubleRestrictionPair
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThKSumm

theorem GlobalTheory.ThKSumm.summable_of_isoPlane (hKP : GlobalTheory.ThK.KP) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d d₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (W₁ : Spc F E d₁) (M : Model σ X W) (M₁ : Model σ X W₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ)
    (hH' : H'.IsAdapted σ B W W₁ i₀ i₁) (hM₁ : M₁.IsGood B.ψ) (e₀ : Fn F n d →ₗ[ℂ] Fn F n d₁) (he₀ : IsEv B M M₁ 1 H'.ι (iso0 n H') e₀)
    (n₁ : ℕ) (X₁ : Spc F E n₁) (H : Plane E n n₁) (j₀ j₁ : ℕ) (M₂ : Model σ X₁ W₁) (hH : H.IsAdapted σ B X X₁ j₀ j₁) (hM₂ : M₂.IsGood B.ψ)
    (e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁) (he : IsEv B M M₂ H.ι H'.ι (isoA H H') e)
    (γ : {x : Fin n → E // x ≠ 0 ∧ form σ X.J x x = 0} → UA σ X.J) (hγ : ∀ x, γ x ∈ ratU σ X.J ∧ mat (γ x) *ᵥ incV F x.1 = incV F H.x)
    (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ) (hP : IsPair B M χX χW om r s r' s') (Ψ : Fn F n d) (hΨ : Ψ ∈ schA F (Fin n × Fin d))
    (hiso : DescB.IsIsoPlane σ B H' W W₁) :
    Summable fun x => thetaSum F (e (M.co.rho B.ψ (shiftA H H' 1) (om (γ x, 1) Ψ))) := by sorry
