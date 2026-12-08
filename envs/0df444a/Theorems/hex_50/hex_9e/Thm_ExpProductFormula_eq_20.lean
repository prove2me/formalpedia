-- Prove2me | Theorems.hex_50.hex_9e.Thm_ExpProductFormula_eq_20
-- name    : ExpProductFormula.eq_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:39.299764+00:00
-- url     : https://prove2.me/theorems/509ef576-fa34-545c-beca-186f39ed4723
-- title:
--   Eq. (20) and Eq. (1): e^{xA}e^{xB} = e^{x(A+B) + x²[A,B]/2 + O(x³)}, so the Trotter decomposition is first order
-- statement:
--   For $A,B$ in a complete normed real algebra, as $x\to0$: (a) $e^{xA}e^{xB}=e^{x(A+B)+\frac12x^2[A,B]}+O(x^3)$ (Eq. (20)); (b) $e^{x(A+B)}=e^{xA}e^{xB}+O(x^2)$ (Eq. (1)).
--
--   Differences from the source:
--   - reading: arbitrary operators A, B ("with some commutation relation [A, B] ≠ 0") → arbitrary elements of any complete normed algebra over ℝ (matrices of any size, bounded operators on a Banach space); no commutation hypothesis; reason: standing assumption p. 1: exp must be a convergent power series, so the operators are bounded; [A, B] ≠ 0 only says the operators need not commute, and every claim also holds for commuting A, B
--   - encoding: remainder inside the exponent, e^{X(x) + O(x^k)} → product form e^{X(x)} + O(x^k), as Asymptotics.IsBigO at 𝓝 0 against x^k; reason: X(x) → X(0) and exp is a local diffeomorphism near X(0) with locally Lipschitz inverse, so both forms are equivalent
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (20) and Eq. (1), p. 3

import Mathlib
import Definitions.hex_c0.hex_d6.Def_ExpProductFormula_Splitting

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology

namespace ExpProductFormula

/-- Eq. (20) and Eq. (1) (arXiv:math-ph/0506007v1, p. 3 and p. 1). For `A, B` in a complete
normed real algebra, as `x → 0`:
(a) `e^{xA} e^{xB} = e^{x(A+B) + (1/2)x²[A,B]} + O(x³)` (Eq. (20));
(b) `e^{x(A+B)} = e^{xA} e^{xB} + O(x²)` (Eq. (1), the Trotter formula is first order). -/
theorem eq_20 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    ((fun x : ℝ => exp (x • A) * exp (x • B) - exp (x • (A + B) + (x ^ 2 / 2) • comm A B))
        =O[𝓝 0] fun x => x ^ 3) ∧
      ((fun x : ℝ => exp (x • (A + B)) - exp (x • A) * exp (x • B)) =O[𝓝 0] fun x => x ^ 2) := by sorry

end ExpProductFormula
