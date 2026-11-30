-- Prove2me | Theorems.hex_c8.hex_d7.Thm_UpperTheory_ConvolutionTheory_FX_taylor_smooth
-- name    : UpperTheory.ConvolutionTheory.FX.taylor_smooth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:19:06.112478+00:00
-- url     : https://prove2.me/theorems/c8d75348-b76e-567d-adcd-b818dfb5d0c7
-- title:
--   FX: taylor smooth
-- statement:
--   The FX construction uses the taylor smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/Taylor.lean#L8-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/Taylor.lean#L8-L82

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_a9.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumTaylorOfExpBounds
import Definitions.hex_74.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Taylor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx
open scoped ContDiff

theorem UpperTheory.ConvolutionTheory.FX.taylor_smooth :
    ∀ (ι : Type) [Fintype ι] (c : (ι → ℝ) → ℂ), ContDiff ℝ ∞ c → ∀ (H v : ι → ℝ) (M C : ℝ), (∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ‖iteratedFDeriv ℝ k c (H + t • v) (fun _ => v)‖ ≤ M * C ^ k) → HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * iteratedFDeriv ℝ k c H (fun _ => v)) (c (H + v)) := by sorry
