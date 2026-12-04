-- Prove2me | Theorems.hex_83.hex_ae.Thm_GlobalTheory_ThetaUnfold_theta_unfold_mirabolic
-- name    : GlobalTheory.ThetaUnfold.theta_unfold_mirabolic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:37.898695+00:00
-- url     : https://prove2.me/theorems/83aec2f2-fcb1-519a-97f5-de24a4799dd6
-- title:
--   Theta Unfold: theta unfold mirabolic
-- statement:
--   The Theta Unfold construction uses the theta unfold mirabolic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralThetaSeriesUnfoldMirabolic.lean#L16-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralThetaSeriesUnfoldMirabolic.lean#L16-L46

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralThetaSeriesUnfoldMirabolic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.CuspRep
open scoped ENNReal Matrix
open GlobalTheory GlobalTheory.ThetaUnfold
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.ThetaUnfold.theta_unfold_mirabolic (l : Fin a) (_hl : l.val + 1 = a) (P : Subgroup (GL (Fin a) E))
    (hP : ∀ γ : GL (Fin a) E, γ ∈ P ↔ ∀ j, γ.val l j = if j = l then 1 else 0) [MeasurableSpace (GA E a)] [BorelSpace (GA E a)]
    [MeasurableSpace (Fin a → Ad E)] [BorelSpace (Fin a → Ad E)] (μ : Measure (GA E a)) [μ.IsHaarMeasure]
    {𝓕 𝓕' : Set (GA E a)} (h𝓕 : IsFundamentalDomain (ratGL E a).range 𝓕 μ)
    (h𝓕' : IsFundamentalDomain (P.map (ratGL E a)) 𝓕' μ) :
    (∀ F : GA E a × (Fin a → Ad E) → ℝ≥0∞, Measurable F → (∀ γ g y, F (ratGL E a γ * g, y) = F (g, y)) →
      ∫⁻ g in 𝓕, ∑' ξ : {ξ : Fin a → E // ξ ≠ 0}, F (g, (algebraMap E (Ad E) ∘ ξ.1) ᵥ* g.val) ∂μ =
        ∫⁻ g in 𝓕', F (g, (Pi.single l 1 : Fin a → Ad E) ᵥ* g.val) ∂μ) ∧
    ∀ F : GA E a × (Fin a → Ad E) → ℂ, Measurable F → (∀ γ g y, F (ratGL E a γ * g, y) = F (g, y)) →
      ∫⁻ g in 𝓕, ∑' ξ : {ξ : Fin a → E // ξ ≠ 0}, ‖F (g, (algebraMap E (Ad E) ∘ ξ.1) ᵥ* g.val)‖ₑ ∂μ < ⊤ →
      (∀ᵐ g ∂μ.restrict 𝓕,
        Summable fun ξ : {ξ : Fin a → E // ξ ≠ 0} => ‖F (g, (algebraMap E (Ad E) ∘ ξ.1) ᵥ* g.val)‖) ∧
      IntegrableOn (fun g => ∑' ξ : {ξ : Fin a → E // ξ ≠ 0}, F (g, (algebraMap E (Ad E) ∘ ξ.1) ᵥ* g.val)) 𝓕 μ ∧
      IntegrableOn (fun g => F (g, (Pi.single l 1 : Fin a → Ad E) ᵥ* g.val)) 𝓕' μ ∧
      ∫ g in 𝓕, ∑' ξ : {ξ : Fin a → E // ξ ≠ 0}, F (g, (algebraMap E (Ad E) ∘ ξ.1) ᵥ* g.val) ∂μ =
        ∫ g in 𝓕', F (g, (Pi.single l 1 : Fin a → Ad E) ᵥ* g.val) ∂μ := by sorry
