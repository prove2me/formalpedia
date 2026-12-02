-- Prove2me | Theorems.hex_75.hex_73.Thm_RationalPolynomialSolvability_htp_over_Z_undecidable
-- name    : RationalPolynomialSolvability.htp_over_Z_undecidable
-- status  : Open
-- author  : @LG
-- created : 2026-12-02T01:05:51.024481+00:00
-- url     : https://prove2.me/theorems/7573c5f8-c2a8-541c-bd5f-72beb964e3bc
-- title:
--   Undecidability of integer polynomial solvability
-- statement:
--   For finite integer-coefficient polynomial expressions in an arbitrary finite number of variables, there is no total computable Boolean procedure that returns true exactly when the expression has an integer zero. The variables are indexed by natural numbers, and the input is the natural-number encoding of the finite expression. This is the classical Davis–Putnam–Robinson–Matiyasevich undecidability theorem, in the single-equation formulation.
-- source:
--   Davis–Putnam–Robinson–Matiyasevich theorem; see William Gasarch, “Hilbert’s Tenth Problem: Refinements and Variants,” 2021 survey, §2: https://arxiv.org/abs/2104.07220

import Mathlib
import Definitions.hex_33.hex_39.Def_RationalPolynomialSolvability

namespace RationalPolynomialSolvability
theorem htp_over_Z_undecidable :
    ¬ ∃ dec : ℕ → Bool,
      Computable dec ∧
      ∀ p : PolyExpr,
        (dec (Encodable.encode p) = true ↔ HasIntegerZero p) := by
  sorry
end RationalPolynomialSolvability
