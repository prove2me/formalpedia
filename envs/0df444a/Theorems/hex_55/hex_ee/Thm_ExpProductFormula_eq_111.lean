-- Prove2me | Theorems.hex_55.hex_ee.Thm_ExpProductFormula_eq_111
-- name    : ExpProductFormula.eq_111
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:51.941689+00:00
-- url     : https://prove2.me/theorems/55eed444-ff32-5e47-a862-749eab6e0bf5
-- title:
--   Eq. (111): the x³ term of the BCH exponent is (x³/12)([A,[A,B]] + [[A,B],B])
-- statement:
--   For $A,B$ in a complete normed real algebra, as $x\to0$: (a) $e^{xA}e^{xB}=e^{x(A+B)+\frac{x^2}2[A,B]+\frac{x^3}{12}([A,[A,B]]+[[A,B],B])}+O(x^4)$; (b) $\Phi(x)=\log(e^{xA}e^{xB})=x(A+B)+\frac{x^2}2[A,B]+\frac{x^3}{12}([A,[A,B]]+[[A,B],B])+O(x^4)$, where $\frac{x^3}{12}(\delta_A^2B+\delta_B^2A)=\frac{x^3}{12}([A,[A,B]]+[[A,B],B])$.
--
--   Differences from the source:
--   - reading: arbitrary operators A, B ("with some commutation relation [A, B] ≠ 0") → arbitrary elements of any complete normed algebra over ℝ (matrices of any size, bounded operators on a Banach space); no commutation hypothesis; reason: standing assumption p. 1: exp must be a convergent power series, so the operators are bounded; [A, B] ≠ 0 only says the operators need not commute, and every claim also holds for commuting A, B
--   - encoding: remainder inside the exponent, e^{X(x) + O(x^k)} → product form e^{X(x)} + O(x^k), as Asymptotics.IsBigO at 𝓝 0 against x^k; reason: X(x) → X(0) and exp is a local diffeomorphism near X(0) with locally Lipschitz inverse, so both forms are equivalent
--   - encoding: the x² term of Φ (from (20)) → stated together with the x³ term; reason: the x³ coefficient is meaningful only modulo the lower orders
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (111), p. 15

import Mathlib
import Definitions.hex_c0.hex_d6.Def_ExpProductFormula_Splitting
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology

namespace ExpProductFormula

/-- Eq. (111) (arXiv:math-ph/0506007v1, p. 15). Let `𝔸` be a complete normed real algebra and
`A, B ∈ 𝔸`. The third-order term of the Baker–Campbell–Hausdorff exponent `Φ(x)` of
`e^{Φ(x)} = e^{xA} e^{xB}` is `(x³/12)(δ_A²B + δ_B²A) = (x³/12)([A,[A,B]] + [[A,B],B])`; as
`x → 0`:
(a) `e^{xA} e^{xB} = e^{x(A+B) + (x²/2)[A,B] + (x³/12)([A,[A,B]] + [[A,B],B])} + O(x⁴)`;
(b) `Φ(x) = log(e^{xA}e^{xB}) = x(A+B) + (x²/2)[A,B] + (x³/12)([A,[A,B]] + [[A,B],B]) + O(x⁴)`. -/
theorem eq_111 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    ((fun x : ℝ => exp (x • A) * exp (x • B) -
        exp (x • (A + B) + (x ^ 2 / 2) • comm A B +
          (x ^ 3 / 12) • (comm A (comm A B) + comm (comm A B) B)))
      =O[𝓝 0] fun x => x ^ 4) ∧
    ((fun x : ℝ => bchPhi A B x -
        (x • (A + B) + (x ^ 2 / 2) • comm A B +
          (x ^ 3 / 12) • (comm A (comm A B) + comm (comm A B) B)))
      =O[𝓝 0] fun x => x ^ 4) := by sorry

end ExpProductFormula
