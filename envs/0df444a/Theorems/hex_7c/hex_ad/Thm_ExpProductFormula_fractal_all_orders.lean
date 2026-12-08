-- Prove2me | Theorems.hex_7c.hex_ad.Thm_ExpProductFormula_fractal_all_orders
-- name    : ExpProductFormula.fractal_all_orders
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:20.790174+00:00
-- url     : https://prove2.me/theorems/7cad6c7c-7feb-57d6-9b1b-559ca31f961f
-- title:
--   Fractal decomposition, all orders (Sect. 3, p. 8): S_{2k}(x) = S_{2k−2}(s x)²S_{2k−2}((1−4s)x)S_{2k−2}(s x)² is a (2k)th-order approximant for every k ≥ 1
-- statement:
--   Let $\mathbb A$ be a complete normed real algebra and $A,B\in\mathbb A$. Starting from $S_2(x)=e^{(x/2)A}e^{xB}e^{(x/2)A}$ (37), define $S_{2k+2}(x)=S_{2k}(s_{2k}x)^2S_{2k}((1-4s_{2k})x)S_{2k}(s_{2k}x)^2$ with $s_{2k}=1/(4-4^{1/(2k+1)})$. Then for every $k\ge1$: $s_{2k}$ solves $4s^{2k+1}+(1-4s)^{2k+1}=0$, and $S_{2k}$ is a $(2k)$th-order approximant, $S_{2k}(x)=e^{x(A+B)}+O(x^{2k+1})$ as $x\to0$.
--
--   Differences from the source:
--   - generalization: S₄, S₆, S₈ stated explicitly, then "We can continue this recursive procedure" → the order statement for every k ≥ 1; reason: specializes to (37) (k = 1) and (43)–(49) (k = 2, 3, 4); the paper asserts the continuation
--   - reading: arbitrary operators A, B ("with some commutation relation [A, B] ≠ 0") → arbitrary elements of any complete normed algebra over ℝ (matrices of any size, bounded operators on a Banach space); no commutation hypothesis; reason: standing assumption p. 1: exp must be a convergent power series, so the operators are bounded; [A, B] ≠ 0 only says the operators need not commute, and every claim also holds for commuting A, B
--   - encoding: remainder inside the exponent, e^{X(x) + O(x^k)} → product form e^{X(x)} + O(x^k), as Asymptotics.IsBigO at 𝓝 0 against x^k; reason: X(x) → X(0) and exp is a local diffeomorphism near X(0) with locally Lipschitz inverse, so both forms are equivalent
--   - reading: "ending up with the exact time evolution, where the diagram ultimately becomes a fractal object" → not stated; reason: no mode of convergence or range of x is given; the precise content of "continue this recursive procedure" is the order statement for every k
--   - encoding: s_{2k−2} = 1/(4 − 4^{1/(2k−1)}) and S_{2k} → fractalCoeff k = 1/(4 − 4^{1/(2k+1)}) (Real.rpow of the positive base 4, the real root) and fractalS A B k = S_{2k}; reason: index shift only; the value of fractalS at k = 0 is never used
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Fractal decomposition, all orders (Sect. 3, p. 8), p. 8

import Mathlib
import Definitions.hex_c0.hex_d6.Def_ExpProductFormula_Splitting

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology

namespace ExpProductFormula

/-- Fractal decomposition at every order (arXiv:math-ph/0506007v1, Sect. 3, p. 8: "We can continue
this recursive procedure"). Let `𝔸` be a complete normed real algebra and `A, B ∈ 𝔸`. Starting
from `S₂(x) = e^{(x/2)A} e^{xB} e^{(x/2)A}` (Eq. (37)), define
`S_{2k+2}(x) = S_{2k}(s_{2k}x)² S_{2k}((1 − 4s_{2k})x) S_{2k}(s_{2k}x)²` with
`s_{2k} = 1/(4 − 4^{1/(2k+1)})` (`fractalS A B k` is `S_{2k}`, `fractalCoeff k` is `s_{2k}`). Then
for every `k ≥ 1`: `s_{2k}` solves `4s^{2k+1} + (1 − 4s)^{2k+1} = 0`, and `S_{2k}` is a
`(2k)`th-order approximant, `S_{2k}(x) = e^{x(A+B)} + O(x^{2k+1})` as `x → 0`. -/
theorem fractal_all_orders {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A B : 𝔸) (k : ℕ) (hk : 1 ≤ k) :
    4 * fractalCoeff k ^ (2 * k + 1) + (1 - 4 * fractalCoeff k) ^ (2 * k + 1) = 0 ∧
      (fun x : ℝ => fractalS A B k x - exp (x • (A + B))) =O[𝓝 0] fun x => x ^ (2 * k + 1) := by sorry

end ExpProductFormula
