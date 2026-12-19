-- Prove2me | Theorems.hex_51.hex_42.Thm_UpperTheory_norm_generator_le_of_polynomial_annihilated
-- name    : UpperTheory.norm_generator_le_of_polynomial_annihilated
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:38:00.439347+00:00
-- url     : https://prove2.me/theorems/5142e6e3-7740-5d6b-97a1-281ae4f4eed9
-- title:
--   Upper Theory: norm generator le of polynomial annihilated
-- statement:
--   The Upper Theory construction uses the norm generator le of polynomial annihilated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/NormGeneratorLeOfPolynomialAnnihilated.lean#L7-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/NormGeneratorLeOfPolynomialAnnihilated.lean#L7-L88

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_d0.hex_98.Def_Development_AutomorphicArithmetic_TwistedTraces_NormSkewAdjointLeOfEigenvalueBound
import Definitions.hex_95.hex_0e.Def_Development_AutomorphicArithmetic_TwistedTraces_NormGeneratorLeOfPolynomialAnnihilated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C Polynomial Topology

theorem UpperTheory.norm_generator_le_of_polynomial_annihilated :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (u : ℝ → Module.End ℂ E) (D : Module.End ℂ E) (p : ℝ → ℂ[X]) (M : ℝ), u 0 = 1 → (∀ s t, u (s + t) = u s * u t) → (∀ t x, ‖u t x‖ = ‖x‖) → (∀ x, HasDerivAt (fun t : ℝ => u t x) (D x) 0) → (∀ t, aeval (u t) (p t) = 0) → (∀ z : ℂ, (∀ t : ℝ, (p t).IsRoot (Complex.exp (z * t))) → ‖z‖ ≤ M) → ∀ x, ‖D x‖ ≤ M * ‖x‖ := by sorry
