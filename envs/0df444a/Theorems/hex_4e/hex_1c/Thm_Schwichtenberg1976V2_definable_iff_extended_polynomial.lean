-- Prove2me | Theorems.hex_4e.hex_1c.Thm_Schwichtenberg1976V2_definable_iff_extended_polynomial
-- name    : Schwichtenberg1976V2.definable_iff_extended_polynomial
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-02T06:12:30.071994+00:00
-- url     : https://prove2.me/theorems/4e1cedd9-9d1f-4edf-a9bb-00a0da4beef0
-- title:
--   Schwichtenberg's Definability Theorem: λ-Definable Functions over `ν` are Exactly the Extended Polynomials
-- statement:
--   A `k`-ary numerical function `f : ℕ^k → ℕ` is λ-definable over the Church numeral type `ν = (0 → 0) → (0 → 0)` in the simply typed λ-calculus if and only if `f` is an extended polynomial (`IsExtendedPolyInd f`), and if and only if `f` is definable from polynomials by case distinction on the vanishing or non-vanishing of its arguments (`IsPiecewisePolynomial k f`).
-- source:
--   Helmut Schwichtenberg, 'Definierbare Funktionen im λ-Kalkül mit Typen', Archiv für mathematische Logik und Grundlagenforschung 17, 1975/1976, pp. 113-114 (doi:10.1007/BF02011242). pp. 113-114.

import Definitions.hex_c4.hex_98.Def_Schwichtenberg1976V2_Lambda

namespace Schwichtenberg1976V2

/-- **Schwichtenberg's Definability Theorem** (pp. 113–114):
A `k`-ary numerical function `f : (Fin k → Nat) → Nat` is λ-definable over the Church
numeral type `ν = (0 → 0) → (0 → 0)` in the simply typed λ-calculus if and only if
`f` is an extended polynomial (`IsExtendedPolyInd f`), and if and only if `f` is definable
from polynomials by case distinction on the vanishing or non-vanishing of its arguments
(`IsPiecewisePolynomial k f`). -/
theorem definable_iff_extended_polynomial
    (k : Nat) (f : (Fin k → Nat) → Nat) :
    (IsPiecewisePolynomial k f ↔ IsExtendedPolyInd f) ∧
    (IsLambdaDefinable k f ↔ IsExtendedPolyInd f) ∧
    (IsLambdaDefinable k f ↔ IsPiecewisePolynomial k f) := by
  sorry

end Schwichtenberg1976V2
