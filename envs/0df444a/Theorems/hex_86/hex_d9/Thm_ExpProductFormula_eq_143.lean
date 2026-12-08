-- Prove2me | Theorems.hex_86.hex_d9.Thm_ExpProductFormula_eq_143
-- name    : ExpProductFormula.eq_143
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:06.218728+00:00
-- url     : https://prove2.me/theorems/86d9767c-1946-5d2c-95b4-960327acafc8
-- title:
--   Eq. (143): e^{xA}e^{xB}e^{−x²[A,B]/2} = e^{x(A+B)+O(x³)}
-- statement:
--   For $A,B$ in a complete normed real algebra, $e^{xA}e^{xB}e^{-\frac12x^2[A,B]}=e^{x(A+B)}+O(x^3)$ as $x\to0$.
--
--   Differences from the source:
--   - reading: arbitrary operators A, B ("with some commutation relation [A, B] ≠ 0") → arbitrary elements of any complete normed algebra over ℝ (matrices of any size, bounded operators on a Banach space); no commutation hypothesis; reason: standing assumption p. 1: exp must be a convergent power series, so the operators are bounded; [A, B] ≠ 0 only says the operators need not commute, and every claim also holds for commuting A, B
--   - encoding: remainder inside the exponent, e^{X(x) + O(x^k)} → product form e^{X(x)} + O(x^k), as Asymptotics.IsBigO at 𝓝 0 against x^k; reason: X(x) → X(0) and exp is a local diffeomorphism near X(0) with locally Lipschitz inverse, so both forms are equivalent
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (143), p. 18

import Mathlib
import Definitions.hex_c0.hex_d6.Def_ExpProductFormula_Splitting

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology

namespace ExpProductFormula

/-- Eq. (143) (arXiv:math-ph/0506007v1, p. 18). For `A, B` in a complete normed real algebra, the
second-order correction of the Trotter approximant (142) can be cancelled:
`e^{xA} e^{xB} e^{−(1/2)x²[A,B]} = e^{x(A+B)} + O(x³)` as `x → 0`. -/
theorem eq_143 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    (fun x : ℝ => exp (x • A) * exp (x • B) * exp ((-(x ^ 2 / 2)) • comm A B) - exp (x • (A + B)))
      =O[𝓝 0] fun x => x ^ 3 := by sorry

end ExpProductFormula
