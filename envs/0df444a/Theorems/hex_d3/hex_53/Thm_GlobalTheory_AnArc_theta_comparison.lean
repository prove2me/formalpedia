-- Prove2me | Theorems.hex_d3.hex_53.Thm_GlobalTheory_AnArc_theta_comparison
-- name    : GlobalTheory.AnArc.theta_comparison
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:30:49.829036+00:00
-- url     : https://prove2.me/theorems/d353f13e-2808-5eb2-bcee-89b687a785af
-- title:
--   An Arc: theta comparison
-- statement:
--   The An Arc construction uses the theta comparison property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CharEqOfThetaCharEqMul.lean#L405-L510
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CharEqOfThetaCharEqMul.lean#L405-L510

import Mathlib
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_0e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TwoDvdMultiplierOfThetaZActEqUnitMul
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi thetaChar thetaCharOff omegaStd)
open ReciprocityTheory.PTheta Matrix
open GlobalTheory.AnArc
open ThetaCompare
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O}

theorem GlobalTheory.AnArc.theta_comparison (A : AnArc O) {T₀ : ℝ} (hT : A.IsConvLine T₀) {g : ℕ} (h₀ : A.V ≃ₗ[ℂ] (Fin g → ℂ))
    {th : (Fin A.gB → ℂ) → ℂ} (hth : th ∈ A.Theta 1 0) (hne : th ≠ 0)
    (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] A.La) (hEF : ∀ u v, A.EF (bas u) (bas v) = -omegaStd u v)
    (S : Finset (Fin g)) (hS : ∀ u, (bas u).y = 0 ↔ ∀ k ∈ S, u (.inr k) = 0)
    (h : Matrix (Fin g) (Fin g) ℂ) (τ : ℂ → Matrix (Fin g) (Fin g) ℂ)
    (hP : ∀ w k, h *ᵥ h₀ (A.Pw w (bas (Pi.single (.inl k) 1))) = Pi.single k 1 ∧
      h *ᵥ h₀ (A.Pw w (bas (Pi.single (.inr k) 1))) = τ w *ᵥ Pi.single k 1) :
    IsUnit h ∧ (∀ w : ℂ, T₀ < w.im → (τ w).IsSymm ∧ ((τ w).map Complex.im).PosDef) ∧
    ∃ c₁ c₂ : Fin g → ℂ, (∀ k, c₁ k = 0 ∨ c₁ k = 1 / 2) ∧ (∀ k, c₂ k = 0 ∨ c₂ k = 1 / 2) ∧ (∀ k ∈ S, c₁ k = 0) ∧
      (∃ (Q : A.V → ℂ) (κ : ℂ),
        (∃ B : A.V →ₗ[ℂ] A.V →ₗ[ℂ] ℂ, (∀ v v', B v v' = B v' v) ∧ ∀ v, Q v = B v v) ∧
        Differentiable ℂ Q ∧ Q 0 = 0 ∧ κ ≠ 0 ∧
        (∀ w : ℂ, T₀ < w.im → ∀ v,
          A.Sum 1 0 th w v = κ * Complex.exp (Q v) * thetaChar (τ w) c₁ c₂ (h *ᵥ h₀ v)) ∧
        ∀ (w : ℂ) v, th v.2 = κ * Complex.exp (Q v) * thetaCharOff S (τ w) c₁ c₂ (h *ᵥ h₀ v)) ∧
      ∀ c₁' c₂' : Fin g → ℂ, (∀ k, c₁' k = 0 ∨ c₁' k = 1 / 2) → (∀ k, c₂' k = 0 ∨ c₂' k = 1 / 2) →
        ∀ w₁ : ℂ, T₀ < w₁.im → ∀ f : A.V → ℂ, Differentiable ℂ f → (∀ v, f v ≠ 0) →
          (∀ v, A.Sum 1 0 th w₁ v = f v * thetaChar (τ w₁) c₁' c₂' (h *ᵥ h₀ v)) → c₁' = c₁ ∧ c₂' = c₂ := by sorry
