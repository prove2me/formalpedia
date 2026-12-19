-- Prove2me | Theorems.hex_ba.hex_6a.Thm_UpperTheory_norm_skewAdjoint_le_of_eigenvalue_bound
-- name    : UpperTheory.norm_skewAdjoint_le_of_eigenvalue_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:34:49.398314+00:00
-- url     : https://prove2.me/theorems/ba6a512c-4791-58a0-aae5-6e0a62734ed3
-- title:
--   Upper Theory: norm skew Adjoint le of eigenvalue bound
-- statement:
--   The Upper Theory construction uses the norm skew Adjoint le of eigenvalue bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/NormSkewAdjointLeOfEigenvalueBound.lean#L6-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/NormSkewAdjointLeOfEigenvalueBound.lean#L6-L43

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_d0.hex_98.Def_Development_AutomorphicArithmetic_TwistedTraces_NormSkewAdjointLeOfEigenvalueBound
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

theorem UpperTheory.norm_skewAdjoint_le_of_eigenvalue_bound :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (D : Module.End ℂ E) (M : ℝ), (∀ x y, inner ℂ (D x) y + inner ℂ x (D y) = 0) → (∀ z : ℂ, D.HasEigenvalue z → ‖z‖ ≤ M) → ∀ x, ‖D x‖ ≤ M * ‖x‖ := by sorry
