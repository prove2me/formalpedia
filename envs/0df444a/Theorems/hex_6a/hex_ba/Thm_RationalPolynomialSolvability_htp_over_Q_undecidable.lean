-- Prove2me | Theorems.hex_6a.hex_ba.Thm_RationalPolynomialSolvability_htp_over_Q_undecidable
-- name    : RationalPolynomialSolvability.htp_over_Q_undecidable
-- status  : Open
-- author  : @LG
-- created : 2026-12-02T01:06:24.696163+00:00
-- url     : https://prove2.me/theorems/6aba9b42-26b5-55f2-bfd1-5703e17062e6
-- title:
--   Undecidability of rational polynomial solvability
-- statement:
--   For finite polynomial expressions with integer coefficients and an arbitrary finite number of variables, there is no total computable Boolean procedure that, on the natural-number code of each expression, returns true exactly when the equation has a solution over $\mathbb{Q}$. The assertion concerns deciding whether a rational zero exists; it does not require producing a witness. The target is the ordinary rational-solvability problem, with no height predicates or other extra input language.
-- source:
--   OpenAI, “Hilbert’s tenth problem over the rational numbers,” Theorem 1.1, preprint dated 24 September 2026: https://github.com/openai/math/blob/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-September-24-2026/main.pdf. The result is claimed in this preprint; the Oxford seminar notice (16 November 2026) reports that experts are still checking related claims: https://www.maths.ox.ac.uk/node/83086.

import Mathlib
import Definitions.hex_33.hex_39.Def_RationalPolynomialSolvability

namespace RationalPolynomialSolvability
theorem htp_over_Q_undecidable :
    ¬ ∃ dec : ℕ → Bool,
      Computable dec ∧
      ∀ p : PolyExpr,
        (dec (Encodable.encode p) = true ↔ HasRationalZero p) := by
  sorry
end RationalPolynomialSolvability
