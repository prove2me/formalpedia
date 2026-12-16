-- Prove2me | Theorems.hex_d3.hex_9a.Thm_GlobalTheory_T_pair_adapted_plane_is_pair
-- name    : GlobalTheory.T.pair_adapted_plane_is_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:08:39.87865+00:00
-- url     : https://prove2.me/theorems/d39adcee-7c36-57e4-baab-6292a4132bb1
-- title:
--   T: pair adapted plane is pair
-- statement:
--   The T construction uses the pair adapted plane is pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneIsPairStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneIsPairStatement.lean#L12-L13

import Mathlib
import Definitions.hex_65.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneIsPair
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_48.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneIsPairStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pair_adapted_plane_is_pair : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ) (M₁ : Model σ X W₁) (om₁ : Rep σ X W₁) (r₁ s₁ : ℕ), H'.IsAdapted σ B W W₁ i₀ i₁ → IsPair B M₁ χX χW om₁ r s r₁ s₁ → ∀ (e₀ : Fn F n d →ₗ[ℂ] Fn F n d₁), IsEv B M M₁ 1 H'.ι (iso0 n H') e₀ → ∀ (n₂ d₂ : ℕ) (X₂ : Spc F E n₂) (W₂ : Spc F E d₂) (M₂ : Model σ X₂ W₂) (ι : Matrix (Fin n) (Fin n₂) E) (ι' : Matrix (Fin d) (Fin d₂) E) (I : Set (Matrix (Fin n) (Fin d) (AE F E))) (e : Fn F n d →ₗ[ℂ] Fn F n₂ d₂), M₂.IsGood B.ψ → iso0 n H' ⊆ I → IsEv B M M₂ ι ι' I e → ∀ Φ ∈ schA F (Fin n × Fin d), e₀ Φ = 0 → e Φ = 0 := by sorry
