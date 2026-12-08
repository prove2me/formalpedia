-- Prove2me | Theorems.hex_8c.hex_20.Thm_ExpProductFormula_eq_129_64
-- name    : ExpProductFormula.eq_129_64
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:16.007385+00:00
-- url     : https://prove2.me/theorems/8c202e97-877b-5756-b6f5-b59358c4b5ef
-- title:
--   Eq. (129) and Eq. (64) (Ruth's formula): (7/24, 2/3, 3/4, −2/3, −1/24, 1) solves (124)–(128), Ruth's product is third order, and with p₆ = 0 the solution is complex
-- statement:
--   (a) $p=(7/24,2/3,3/4,-2/3,-1/24,1)$ solves (124)–(128) (129). (b) For $A,B$ in any complete normed real algebra, $e^{\frac7{24}xA}e^{\frac23xB}e^{\frac34xA}e^{-\frac23xB}e^{-\frac1{24}xA}e^{xB}=e^{x(A+B)}+O(x^4)$ (64). (c) With $p_6=0$ the equations (124)–(128) have no real solution but have a complex solution.
--
--   Differences from the source:
--   - reading: arbitrary operators A, B ("with some commutation relation [A, B] ≠ 0") → arbitrary elements of any complete normed algebra over ℝ (matrices of any size, bounded operators on a Banach space); no commutation hypothesis; reason: standing assumption p. 1: exp must be a convergent power series, so the operators are bounded; [A, B] ≠ 0 only says the operators need not commute, and every claim also holds for commuting A, B
--   - encoding: remainder inside the exponent, e^{X(x) + O(x^k)} → product form e^{X(x)} + O(x^k), as Asymptotics.IsBigO at 𝓝 0 against x^k; reason: X(x) → X(0) and exp is a local diffeomorphism near X(0) with locally Lipschitz inverse, so both forms are equivalent
--   - reading: "With six variables for five equations, the solution is in fact a continuous line" → not stated; reason: informal: the paper gives no parametrization or regularity of the solution set (Fig. 5 only)
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (129) and Eq. (64) (Ruth's formula), p. 16

import Mathlib
import Definitions.hex_0f.hex_57.Def_ExpProductFormula_Products

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology

namespace ExpProductFormula

/-- Eq. (129) and Eq. (64), Ruth's formula (arXiv:math-ph/0506007v1, pp. 10 and 16).
(a) `p = (7/24, 2/3, 3/4, −2/3, −1/24, 1)` solves the simultaneous equations (124)–(128);
(b) Ruth's formula is a third-order approximant: for `A, B` in any complete normed real algebra,
`e^{(7/24)xA} e^{(2/3)xB} e^{(3/4)xA} e^{−(2/3)xB} e^{−(1/24)xA} e^{xB} = e^{x(A+B)} + O(x⁴)` as
`x → 0` (Eq. (64));
(c) with `p₆ = 0` the five equations have no real solution, but they have a complex solution. -/
theorem eq_129_64 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    OrderConditions ruthCoeffs ∧
    ((fun x : ℝ => exp ((7 / 24 * x) • A) * exp ((2 / 3 * x) • B) * exp ((3 / 4 * x) • A) *
        exp ((-(2 / 3) * x) • B) * exp ((-(1 / 24) * x) • A) * exp (x • B) - exp (x • (A + B)))
      =O[𝓝 0] fun x => x ^ 4) ∧
    (¬ ∃ p : Fin 6 → ℝ, p 5 = 0 ∧ OrderConditions p) ∧
    ∃ p : Fin 6 → ℂ, p 5 = 0 ∧ OrderConditions p := by sorry

end ExpProductFormula
