-- Prove2me | Theorems.hex_da.hex_65.Thm_ExpProductFormula_eq_21
-- name    : ExpProductFormula.eq_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:41.193182+00:00
-- url     : https://prove2.me/theorems/da65b74e-8f3f-5fb3-9a93-50c0b0b63374
-- title:
--   Eq. (21): (e^{(x/n)A}e^{(x/n)B})ⁿ = e^{x(A+B) + (x²/2n)[A,B]} + O(x³/n²), and the correction vanishes as n → ∞
-- statement:
--   For $A,B$ in a complete normed real algebra: (a) for every $R$ there is $C$ such that for all Trotter numbers $n\ge1$ and all $|x|\le R$, $\|(e^{(x/n)A}e^{(x/n)B})^n-e^{x(A+B)+\frac{x^2}{2n}[A,B]}\|\le C|x|^3/n^2$; (b) for every $x$, $(e^{(x/n)A}e^{(x/n)B})^n\to e^{x(A+B)}$ as $n\to\infty$.
--
--   Differences from the source:
--   - reading: arbitrary operators A, B ("with some commutation relation [A, B] ≠ 0") → arbitrary elements of any complete normed algebra over ℝ (matrices of any size, bounded operators on a Banach space); no commutation hypothesis; reason: standing assumption p. 1: exp must be a convergent power series, so the operators are bounded; [A, B] ≠ 0 only says the operators need not commute, and every claim also holds for commuting A, B
--   - encoding: remainder inside the exponent, e^{X(x) + O(x^k)} → product form e^{X(x)} + O(x^k), as Asymptotics.IsBigO at 𝓝 0 against x^k; reason: X(x) → X(0) and exp is a local diffeomorphism near X(0) with locally Lipschitz inverse, so both forms are equivalent
--   - generalization: O(x³/n²) (read for fixed x as n → ∞) → one constant C for all n ≥ 1 and all |x| ≤ R, for every R; reason: the uniform bound implies the fixed-x bound O(1/n²) as n → ∞; the paper writes O(x³/n²), which is uniform in x near 0
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (21), p. 3

import Mathlib
import Definitions.hex_c0.hex_d6.Def_ExpProductFormula_Splitting

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology

namespace ExpProductFormula

/-- Eq. (21) (arXiv:math-ph/0506007v1, p. 3). For `A, B` in a complete normed real algebra and
Trotter number `n ≥ 1`,
`(e^{(x/n)A} e^{(x/n)B})ⁿ = e^{x(A+B) + (x²/2n)[A,B]} + O(x³/n²)`, uniformly for `x` in bounded
sets: for every `R` there is `C` with
`‖(e^{(x/n)A}e^{(x/n)B})ⁿ − e^{x(A+B) + (x²/(2n))[A,B]}‖ ≤ C|x|³/n²` for all `n ≥ 1`, `|x| ≤ R`;
and the correction vanishes as `n → ∞`: `(e^{(x/n)A}e^{(x/n)B})ⁿ → e^{x(A+B)}` for every `x`. -/
theorem eq_21 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    (∀ R : ℝ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, |x| ≤ R →
      ‖(exp ((x / n) • A) * exp ((x / n) • B)) ^ n -
          exp (x • (A + B) + (x ^ 2 / (2 * n)) • comm A B)‖ ≤ C * |x| ^ 3 / (n : ℝ) ^ 2) ∧
      ∀ x : ℝ, Tendsto (fun n : ℕ => (exp ((x / n) • A) * exp ((x / n) • B)) ^ n) atTop
        (𝓝 (exp (x • (A + B)))) := by sorry

end ExpProductFormula
