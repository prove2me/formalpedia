-- Prove2me | Theorems.hex_8c.hex_5a.Thm_Formalism_FourierDecayAlt_P_PBL_cs_choice
-- name    : Formalism.FourierDecayAlt.P.PBL.cs_choice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:55:52.774276+00:00
-- url     : https://prove2.me/theorems/8c5af6a8-b5fa-580d-8fd2-9ac1a25f8fbd
-- title:
--   PBL: cs choice
-- statement:
--   The PBL construction uses the cs choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L274-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L274-L335

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (Dv : V → Prop) (Dw : W → Prop) (β : V → V → ℂ) (γ : W → W → ℂ) (π : V → W → ℂ)

theorem Formalism.FourierDecayAlt.P.PBL.cs_choice (h0 : Dv 0) (hadd : ∀ x y, Dv x → Dv y → Dv (x + y)) (hsmul : ∀ (c : ℂ) x, Dv x → Dv (c • x))
    (h0' : Dw 0) (hadd' : ∀ x y, Dw x → Dw y → Dw (x + y)) (hsmul' : ∀ (c : ℂ) x, Dw x → Dw (c • x))
    (hl : ∀ x₁ x₂ y (c : ℂ), Dv x₁ → Dv x₂ → Dv y → β (x₁ + c • x₂) y = β x₁ y + c * β x₂ y)
    (hr : ∀ x y₁ y₂ (c : ℂ), Dv x → Dv y₁ → Dv y₂ → β x (y₁ + c • y₂) = β x y₁ + conj c * β x y₂)
    (hl' : ∀ x₁ x₂ y (c : ℂ), Dw x₁ → Dw x₂ → Dw y → γ (x₁ + c • x₂) y = γ x₁ y + c * γ x₂ y)
    (hr' : ∀ x y₁ y₂ (c : ℂ), Dw x → Dw y₁ → Dw y₂ → γ x (y₁ + c • y₂) = γ x y₁ + conj c * γ x y₂)
    (hπl : ∀ x₁ x₂ y (c : ℂ), Dv x₁ → Dv x₂ → Dw y → π (x₁ + c • x₂) y = π x₁ y + c * π x₂ y)
    (hπr : ∀ x y₁ y₂ (c : ℂ), Dv x → Dw y₁ → Dw y₂ → π x (y₁ + c • y₂) = π x y₁ + conj c * π x y₂)
    (Vop : V → V) (hV : ∀ x, Dv x → Dv (Vop x))
    (hVlin : ∀ x y (c : ℂ), Dv x → Dv y → Vop (x + c • y) = Vop x + c • Vop y)
    (hiso : ∀ x y, Dv x → Dv y → β (Vop x) (Vop y) = β x y) (Q : ℝ) (hQ : 0 < Q)
    (hCS : ∀ x y, Dv x → Dw y → ‖π x y‖ ^ 2 * Q ≤ (β x x).re * (γ y y).re)
    {α : Type} (Y : Finset α) (u : α → V) (u' : α → W) (hu : ∀ a, Dv (u a)) (hu' : ∀ a, Dw (u' a))
    (κ : ℂ) (cp cm : ℝ) (hcp : 0 < cp) (hcm : 0 < cm) (c d : α → ℂ) :
    ‖∑ p ∈ Y, ∑ q ∈ Y, c p * conj (d q) * (κ * π (Vop (u p)) (u' q))‖ ^ 2 ≤
      (‖κ‖ ^ 2 / (Q * cp * cm)) * ((∑ p ∈ Y, ∑ p' ∈ Y, c p * conj (c p') * ((cp : ℂ) * β (u p) (u p'))).re *
        (∑ q ∈ Y, ∑ q' ∈ Y, d q * conj (d q') * ((cm : ℂ) * γ (u' q) (u' q'))).re) := by sorry
