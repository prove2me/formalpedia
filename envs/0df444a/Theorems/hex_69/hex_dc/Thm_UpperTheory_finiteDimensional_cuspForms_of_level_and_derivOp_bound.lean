-- Prove2me | Theorems.hex_69.hex_dc.Thm_UpperTheory_finiteDimensional_cuspForms_of_level_and_derivOp_bound
-- name    : UpperTheory.finiteDimensional_cuspForms_of_level_and_derivOp_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:46:21.727613+00:00
-- url     : https://prove2.me/theorems/69dc869d-4da9-5ced-8217-e776c763dbf2
-- title:
--   Upper Theory: finite Dimensional cusp Forms of level and deriv Op bound
-- statement:
--   The Upper Theory construction uses the finite Dimensional cusp Forms of level and deriv Op bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/FiniteDimensionalCuspFormsOfLevelAndDerivOpBound.lean#L11-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/FiniteDimensionalCuspFormsOfLevelAndDerivOpBound.lean#L11-L37

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_74.hex_d5.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsNhdsDisplacementLeHalfOfDerivOpBound
import Definitions.hex_b3.hex_ed.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsNhdsOneNormOneGLFactorization
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsApproximateIdentityIntegrated
import Definitions.hex_a2.hex_b8.Def_Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalOfCompactNearIdentity
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_40.hex_26.Def_Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalCuspFormsOfLevelAndDerivOpBound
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

theorem UpperTheory.finiteDimensional_cuspForms_of_level_and_derivOp_bound :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (d : ℕ) (b : Module.Basis (Fin d) ℝ (isExpLieAlgebra K n).lieSubalgebra) (C : ℝ) (U : Subgroup (AdelicGLn.integralFiniteGL K n)) (S : Submodule ℂ (cuspForms K n)), IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)) → S ≤ centralCuspForms K n → (∀ φ ∈ S, ∀ u ∈ U, finRepCusp K n (u : AdelicGLn.integralFiniteGL K n) φ = φ) → (∀ φ ∈ S, ∀ i, ‖cuspVecL μ ((gkModuleCusp K n).ρ (b i) φ)‖ ≤ C * ‖cuspVecL μ φ‖) → FiniteDimensional ℂ S := by sorry
