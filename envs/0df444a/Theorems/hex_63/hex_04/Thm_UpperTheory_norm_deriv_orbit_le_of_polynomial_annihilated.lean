-- Prove2me | Theorems.hex_63.hex_04.Thm_UpperTheory_norm_deriv_orbit_le_of_polynomial_annihilated
-- name    : UpperTheory.norm_deriv_orbit_le_of_polynomial_annihilated
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:40:07.731344+00:00
-- url     : https://prove2.me/theorems/6304f16a-ed59-50f5-aa92-06b1394d3e9c
-- title:
--   Upper Theory: norm deriv orbit le of polynomial annihilated
-- statement:
--   The Upper Theory construction uses the norm deriv orbit le of polynomial annihilated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/NormDerivOrbitLeOfPolynomialAnnihilated.lean#L7-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/NormDerivOrbitLeOfPolynomialAnnihilated.lean#L7-L168

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_95.hex_0e.Def_Development_AutomorphicArithmetic_TwistedTraces_NormGeneratorLeOfPolynomialAnnihilated
import Definitions.hex_a3.hex_c7.Def_Development_AutomorphicArithmetic_TwistedTraces_NormDerivOrbitLeOfPolynomialAnnihilated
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

theorem UpperTheory.norm_deriv_orbit_le_of_polynomial_annihilated :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u : ℝ → H →L[ℂ] H) (p : ℝ → ℂ[X]) (M : ℝ) (v y : H), u 0 = 1 → (∀ s t, u (s + t) = u s * u t) → (∀ t x, ‖u t x‖ = ‖x‖) → FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun t => u t v)) → HasDerivAt (fun t : ℝ => u t v) y 0 → (∀ t, aeval (u t) (p t) v = 0) → (∀ z : ℂ, (∀ t : ℝ, (p t).IsRoot (Complex.exp (z * t))) → ‖z‖ ≤ M) → ‖y‖ ≤ M * ‖v‖ := by sorry
