-- Prove2me | Theorems.hex_bd.hex_33.Thm_UpperTheory_norm_cuspVecL_gk_action_le_of_aeval_eq_zero
-- name    : UpperTheory.norm_cuspVecL_gk_action_le_of_aeval_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:43:23.174851+00:00
-- url     : https://prove2.me/theorems/bd3360d1-202a-5323-a9a3-5978052ed53d
-- title:
--   Upper Theory: norm cusp Vec L gk action le of aeval eq zero
-- statement:
--   The Upper Theory construction uses the norm cusp Vec L gk action le of aeval eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/NormCuspVecLGkActionLeOfAevalEqZero.lean#L34-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/NormCuspVecLGkActionLeOfAevalEqZero.lean#L34-L70

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_b4.hex_5a.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsBoundOfIsRootExpMulForall
import Definitions.hex_a3.hex_c7.Def_Development_AutomorphicArithmetic_TwistedTraces_NormDerivOrbitLeOfPolynomialAnnihilated
import Definitions.hex_c3.hex_9a.Def_Development_AutomorphicArithmetic_TwistedTraces_NormCuspVecLGkActionLeOfAevalEqZero
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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

theorem UpperTheory.norm_cuspVecL_gk_action_le_of_aeval_eq_zero :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (d : ℕ) (p : archCompact K n → ℂ[X]) (Y : (isExpLieAlgebra K n).lieSubalgebra), (∀ k, p k ≠ 0 ∧ (p k).natDegree ≤ d) → (∀ t : ℝ, (isExpLieAlgebra K n).expG (t • (isExpLieAlgebra K n).ofLie Y) ∈ archCompact K n) → ∃ M : ℝ, ∀ φ ∈ centralCuspForms K n, (∀ k, aeval ((gkModuleCusp K n).σ k) (p k) φ = 0) → ‖cuspVecL μ ((gkModuleCusp K n).ρ Y φ)‖ ≤ M * ‖cuspVecL μ φ‖ := by sorry
