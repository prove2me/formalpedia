-- Prove2me | Theorems.hex_c0.hex_9f.Thm_PositivityTheory_ThKF0_adapted_plane_model_evaluation_eq
-- name    : PositivityTheory.ThKF0.adapted_plane_model_evaluation_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:14:25.348115+00:00
-- url     : https://prove2.me/theorems/c09f17a8-61d4-5676-a73c-f7d45b23e19e
-- title:
--   Th KF0: adapted plane model evaluation eq
-- statement:
--   The Th KF0 construction uses the adapted plane model evaluation eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EigenIntertwinerTwoPlanes.lean#L14-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EigenIntertwinerTwoPlanes.lean#L14-L103

import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
import Definitions.hex_e8.hex_c9.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EigenIntertwinerTwoPlanes
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt
set_option maxHeartbeats 1600000

theorem PositivityTheory.ThKF0.adapted_plane_model_evaluation_eq : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (W₁ : Spc F E d₁) (H : Plane E n n₁)
    (H' : Plane E d d₁) (M : Model σ X W) (M₁ : Model σ X₁ W₁), B.IsGood σ → X.IsHerm σ B r s → W.IsSkew σ B r' s' →
    M.IsGood B.ψ → H.IsAdapted σ B X X₁ j₀ j₁ → H'.IsAdapted σ B W W₁ i₀ i₁ → M₁.IsGood B.ψ →
    ∃ (Ma : Model σ X W) (e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁), Ma.IsGood B.ψ ∧ IsEv B Ma M₁ H.ι H'.ι (isoB H H') e := by sorry
