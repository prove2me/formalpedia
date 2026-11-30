-- Prove2me | Theorems.hex_81.hex_cb.Thm_GlobalTheory_T_minpoly_separable_of_no_sq_zero_polynomial_image
-- name    : GlobalTheory.T.minpoly_separable_of_no_sq_zero_polynomial_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:15:24.710409+00:00
-- url     : https://prove2.me/theorems/81cbb616-9753-5452-a1bc-8785c8fd6802
-- title:
--   T: minpoly separable of no sq zero polynomial image
-- statement:
--   The T construction uses the minpoly separable of no sq zero polynomial image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinpolySeparableOfNoSqZeroPolynomialImageStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinpolySeparableOfNoSqZeroPolynomialImageStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolySeparableOfNoSqZeroPolynomialImage
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_a3.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolySeparableOfNoSqZeroPolynomialImageStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.minpoly_separable_of_no_sq_zero_polynomial_image : ∀ (F C : Type) [Field F] [Ring C] [IsSimpleRing C] [Algebra F C] [FiniteDimensional F C] (n : ℕ) (σ : F →+* ℂ) (ψ : C →+* Matrix (Fin n) (Fin n) ℂ), 0 < n → (∀ x : F, ψ (algebraMap F C x) = Matrix.scalar (Fin n) (σ x)) → ∀ c : C, (∀ P : Polynomial ℂ, Polynomial.aeval (ψ c) P * Polynomial.aeval (ψ c) P = 0 → Polynomial.aeval (ψ c) P = 0) → (minpoly F c).Separable := by sorry
