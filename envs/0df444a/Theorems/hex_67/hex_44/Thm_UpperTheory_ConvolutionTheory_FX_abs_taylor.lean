-- Prove2me | Theorems.hex_67.hex_44.Thm_UpperTheory_ConvolutionTheory_FX_abs_taylor
-- name    : UpperTheory.ConvolutionTheory.FX.abs_taylor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:55:57.658859+00:00
-- url     : https://prove2.me/theorems/6744d2db-f1df-5d18-8b22-ced28b17dd40
-- title:
--   FX: abs taylor
-- statement:
--   The FX construction uses the abs taylor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/AbsTaylor.lean#L148-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/AbsTaylor.lean#L148-L229

import Mathlib
import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_15.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Reduce
import Definitions.hex_74.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Taylor
import Definitions.hex_93.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_AbsGrow
import Definitions.hex_99.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_AbsTaylor
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Fx UpperTheory.ConvolutionTheory.BW

theorem UpperTheory.ConvolutionTheory.FX.abs_taylor :
    ∀ (τ κ A V : Type) [Fintype τ] [Nonempty τ] (n r : ℕ) [CommRing A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V] [Module A V]
    [IsScalarTower ℂ A V] (Z : τ × Fin n → A) (H : κ → A) (I : Fin r → A) (t : Multiplicative (Fin r → ℝ) →* A)
    (c : V →ₗ[ℂ] ((Fin r → ℝ) → ℂ)) (idx : Fin n → Fin r) (Λ : τ × Fin n → ℂ) (h : κ → EP (Fin r)) (good : Set κ) (C : ℝ),
    AbsSys Z H I t c idx Λ h good C → ∀ (v x : Fin r → ℝ) (φ : V), HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * c ((∑ j, (v j : ℂ) • I j) ^ k • φ) x) (c (t (Multiplicative.ofAdd v) • φ) x) := by sorry
