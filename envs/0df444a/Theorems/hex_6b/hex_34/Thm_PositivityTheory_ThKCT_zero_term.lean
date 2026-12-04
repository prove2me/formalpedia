-- Prove2me | Theorems.hex_6b.hex_34.Thm_PositivityTheory_ThKCT_zero_term
-- name    : PositivityTheory.ThKCT.zero_term
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:17:37.768198+00:00
-- url     : https://prove2.me/theorems/6b34352b-9bb0-53b9-bf12-d34d89b2f3ee
-- title:
--   Th KCT: zero term
-- statement:
--   The Th KCT construction uses the zero term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/GenAnisoOf.lean#L52-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/GenAnisoOf.lean#L52-L76

import Definitions.hex_a8.hex_71.Def_Development_WeilBound_ThetaLifts_SmallCones_HodgeTateFromSandwich
import Definitions.hex_48.hex_66.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeBasic
import Definitions.hex_64.hex_3d.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaKernelGeneralIdentity
import Definitions.hex_2c.hex_c2.Def_Development_WeilBound_ThetaLifts_SmallCones_GenAnisoOf
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d d₁ : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}

theorem PositivityTheory.ThKCT.zero_term (hM : MixW) (hT : ThetaBasic) {M : Model σ X W} {M₁ : Model σ X W₁} {χX χW om om₁ r s r' s' r₁ s₁ i₀ i₁}
    (hp : IsPair B M χX χW om r s r' s') (hp₁ : IsPair B M₁ χX χW om₁ r s r₁ s₁) (hH : H'.IsAdapted σ B W W₁ i₀ i₁)
    {e} (he : IsEv B M M₁ 1 H'.ι (iso0 n H') e) {c : ℂ} (hc : ∀ φ : UA σ X.J → ℂ, (∀ γ ∈ ratU σ X.J, ∀ g, φ (γ * g) = φ g) →
      ∫ g in M.dom, φ g ∂M.μ = c * ∫ g in M₁.dom, φ g ∂M₁.μ) (C₀ : ℂ) {Φ} (hΦ : Φ ∈ schA F (Fin n × Fin d)) :
    HasLaw W₁ H' χX ((n : ℝ) / 2) (fun h => ∫ g in M.dom, C₀ * thetaSum F (e (om (g, h) Φ)) ∂M.μ) ∧
      ∀ h₁ p, IsLevi H' 1 h₁ p → ∀ h, ∫ g in M.dom, C₀ * thetaSum F (e (om (g, p * h) Φ)) ∂M.μ =
        C₀ * c * M₁.I om₁ (e (om (1, h) Φ)) h₁ := by sorry
