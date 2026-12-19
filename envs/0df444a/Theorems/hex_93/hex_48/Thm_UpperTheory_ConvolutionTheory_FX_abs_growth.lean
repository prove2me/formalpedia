-- Prove2me | Theorems.hex_93.hex_48.Thm_UpperTheory_ConvolutionTheory_FX_abs_growth
-- name    : UpperTheory.ConvolutionTheory.FX.abs_growth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:52:43.999065+00:00
-- url     : https://prove2.me/theorems/9348a628-b2ba-54dc-a02f-dfadaea5552a
-- title:
--   FX: abs growth
-- statement:
--   The FX construction uses the abs growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/AbsGrow.lean#L8-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/AbsGrow.lean#L8-L65

import Mathlib
import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_15.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Reduce
import Definitions.hex_74.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Taylor
import Definitions.hex_93.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_AbsGrow
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Fx UpperTheory.ConvolutionTheory.BW

theorem UpperTheory.ConvolutionTheory.FX.abs_growth :
    ∀ (τ : Type) [Fintype τ] [Nonempty τ] (n : ℕ) (C : ℝ), ∃ K : ℝ, 1 ≤ K ∧ ∀ (κ A V : Type) (r : ℕ) [CommRing A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V] [Module A V]
    [IsScalarTower ℂ A V] (Z : τ × Fin n → A) (H : κ → A) (I : Fin r → A) (t : Multiplicative (Fin r → ℝ) →* A)
    (c : V →ₗ[ℂ] ((Fin r → ℝ) → ℂ)) (idx : Fin n → Fin r) (Λ : τ × Fin n → ℂ) (h : κ → EP (Fin r)) (good : Set κ),
    AbsSys Z H I t c idx Λ h good C → ∀ (φ : V) (R : ℝ), ∃ B : ℝ, ∀ (α : τ × Fin n →₀ ℕ) (x : Fin r → ℝ), ‖x‖ ≤ R →
    ‖c (MvPolynomial.aeval (fun q => algebraMap ℂ A (Λ q) + I (idx q.2)) (MvPolynomial.monomial α (1 : ℂ)) • φ) x‖ ≤ B * K ^ α.degree := by sorry
