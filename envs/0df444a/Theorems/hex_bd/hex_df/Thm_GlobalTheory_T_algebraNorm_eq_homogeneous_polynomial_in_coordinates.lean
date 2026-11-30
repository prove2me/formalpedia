-- Prove2me | Theorems.hex_bd.hex_df.Thm_GlobalTheory_T_algebraNorm_eq_homogeneous_polynomial_in_coordinates
-- name    : GlobalTheory.T.algebraNorm_eq_homogeneous_polynomial_in_coordinates
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:56:02.867276+00:00
-- url     : https://prove2.me/theorems/bddfc8c4-43d4-5e17-9b2d-27644de370aa
-- title:
--   T: algebra Norm eq homogeneous polynomial in coordinates
-- statement:
--   The T construction uses the algebra Norm eq homogeneous polynomial in coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraNormEqHomogeneousPolynomialInCoordinatesStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraNormEqHomogeneousPolynomialInCoordinatesStatement.lean#L6-L9

import Mathlib
import Definitions.hex_f8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraNormEqHomogeneousPolynomialInCoordinates
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_d5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraNormEqHomogeneousPolynomialInCoordinatesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.algebraNorm_eq_homogeneous_polynomial_in_coordinates : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L],
  ∃ f : MvPolynomial (Fin (Module.finrank K L)) K, f.IsHomogeneous (Module.finrank K L) ∧
    ∀ x : L, Algebra.norm K x = MvPolynomial.eval (fun i => (Module.finBasis K L).repr x i) f := by sorry
