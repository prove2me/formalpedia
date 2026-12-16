-- Prove2me | Theorems.hex_79.hex_e0.Thm_GlobalTheory_MixVPlaneRescaled_twist_heis_inv
-- name    : GlobalTheory.MixVPlaneRescaled.twist_heis_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:08:20.62722+00:00
-- url     : https://prove2.me/theorems/79e0fb3c-52a5-5d41-ad8c-2285eaecedb8
-- title:
--   Mix VPlane Rescaled: twist heis inv
-- statement:
--   The Mix VPlane Rescaled construction uses the twist heis inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleSeesaw.lean#L18-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleSeesaw.lean#L18-L113

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_d6.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleSeesawIdentityStatement
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleSeesaw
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
noncomputable section
open GlobalTheory GlobalTheory.MixVPlaneRescaled

theorem GlobalTheory.MixVPlaneRescaled.twist_heis_inv (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (hT : IsTriple B G X om om') (V₂ : Spc F E a) (n₁ d₁ : ℕ) (X₁ : Spc F E n₁) (W₁ : Spc F E d₁) (H₀ : Plane E a n₁)
    (H' : Plane E (a + a') d₁) (j₀ j₁ : ℕ) (M₂ : Model σ X₁ W₁) (e₂ : Fn F a (a + a') →ₗ[ℂ] Fn F n₁ d₁)
    (hH₀ : H₀.IsAdapted σ B (reS G.V V₂) X₁ j₀ j₁) (he : IsEv B G.M M₂ H₀.ι H'.ι (isoA H₀ H') e₂)
    (k : UA σ G.V.J) (c : AE F E) (hx : mat k *ᵥ incV F H₀.x = c • incV F H₀.x)
    (hι : ∀ z : Fin n₁ → AE F E, ∃ d : AE F E, mat k *ᵥ (incM F H₀.ι *ᵥ z) = incM F H₀.ι *ᵥ z + d • incV F H₀.x) :
    (∀ z, ∀ Φ ∈ schA F (Fin a × Fin (a + a')),
      e₂ (om (k, 1) (G.M.co.rho B.ψ (incM F H₀.ι * z * (incM F H'.ι)ᵀ) Φ)) = M₂.co.rho B.ψ z (e₂ (om (k, 1) Φ))) ∧
    ∀ u ∈ isoA (F := F) H₀ H', ∀ Φ ∈ schA F (Fin a × Fin (a + a')), e₂ (om (k, 1) (G.M.co.rho B.ψ u Φ)) = e₂ (om (k, 1) Φ) := by sorry
