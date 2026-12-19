-- Prove2me | Theorems.hex_9b.hex_80.Thm_UpperTheory_eigIn_finite_above_of_isCompactOperator
-- name    : UpperTheory.eigIn_finite_above_of_isCompactOperator
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:35:14.8103+00:00
-- url     : https://prove2.me/theorems/9b80baa6-2660-565a-871e-26276cafff97
-- title:
--   Upper Theory: eig In finite above of is Compact Operator
-- statement:
--   The Upper Theory construction uses the eig In finite above of is Compact Operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/EigInFiniteAboveOfIsCompactOperator.lean#L8-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/EigInFiniteAboveOfIsCompactOperator.lean#L8-L65

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Definitions.hex_32.hex_c5.Def_Development_AutomorphicArithmetic_TwistedTraces_EigInFiniteAboveOfIsCompactOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C

theorem UpperTheory.eigIn_finite_above_of_isCompactOperator :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (W : Submodule ℂ H) (A : H →L[ℂ] H), IsClosed (W : Set H) → IsSelfAdjoint A → (∀ v ∈ W, A v ∈ W) → IsCompactOperator (A ∘L prj W) → ∀ η : ℝ, 0 < η → {x : ℝ | η < x ∧ eigIn W A x ≠ ⊥}.Finite ∧ ∀ x : ℝ, η < x → FiniteDimensional ℂ (eigIn W A x) := by sorry
