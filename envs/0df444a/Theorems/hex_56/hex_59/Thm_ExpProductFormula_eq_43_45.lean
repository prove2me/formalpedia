-- Prove2me | Theorems.hex_56.hex_59.Thm_ExpProductFormula_eq_43_45
-- name    : ExpProductFormula.eq_43_45
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:43.385556+00:00
-- url     : https://prove2.me/theorems/56590d6e-661b-5532-9563-5ed998631ab7
-- title:
--   Eqs. (43)–(45): S₄(x) = S₂(s₂x)²S₂((1−4s₂)x)S₂(s₂x)² with s₂ = 1/(4 − ∛4) is a fourth-order approximant that does not go into the past
-- statement:
--   For $A,B$ in a complete normed real algebra, $s_2=1/(4-\sqrt[3]4)$ and $S_4(x)=S_2(s_2x)^2S_2((1-4s_2)x)S_2(s_2x)^2$: (a) $S_4(x)$ is the eleven-factor product (44) and $S_4(x)S_4(-x)=I$; (b) $s_2$ is the only real root of $4s^3+(1-4s)^3=0$ and $0.414490771794375\le s_2<0.414490771794376$ (45); (c) $S_4(x)=e^{x(A+B)}+O(x^5)$; (d) the cumulative times $s_2,2s_2,1-2s_2,1-s_2$ after the successive $S_2$ factors lie in $[0,1]$.
--
--   Differences from the source:
--   - reading: arbitrary operators A, B ("with some commutation relation [A, B] ≠ 0") → arbitrary elements of any complete normed algebra over ℝ (matrices of any size, bounded operators on a Banach space); no commutation hypothesis; reason: standing assumption p. 1: exp must be a convergent power series, so the operators are bounded; [A, B] ≠ 0 only says the operators need not commute, and every claim also holds for commuting A, B
--   - encoding: remainder inside the exponent, e^{X(x) + O(x^k)} → product form e^{X(x)} + O(x^k), as Asymptotics.IsBigO at 𝓝 0 against x^k; reason: X(x) → X(0) and exp is a local diffeomorphism near X(0) with locally Lipschitz inverse, so both forms are equivalent
--   - encoding: s₂ = 0.414490771794375··· → 0.414490771794375 ≤ s₂ < 0.414490771794376; reason: truncated decimal
--   - reading: "it does not go into the past" → the cumulative times s₂, 2s₂, 1 − 2s₂, 1 − s₂ (and 0, 1) lie in [0, 1]; reason: Fig. 3: the time of the evolution never leaves [0, x]
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (43)–(45), p. 7

import Mathlib
import Definitions.hex_c0.hex_d6.Def_ExpProductFormula_Splitting

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology

namespace ExpProductFormula

/-- Eqs. (43)–(45) (arXiv:math-ph/0506007v1, p. 7). For `A, B` in a complete normed real algebra,
`s₂ = 1/(4 − ∛4)` and `S₄(x) = S₂(s₂x)² S₂((1 − 4s₂)x) S₂(s₂x)²`:
(a) `S₄(x)` is the eleven-factor product (44)
`e^{(s₂/2)xA} e^{s₂xB} e^{s₂xA} e^{s₂xB} e^{((1−3s₂)/2)xA} e^{(1−4s₂)xB} e^{((1−3s₂)/2)xA}
 e^{s₂xB} e^{s₂xA} e^{s₂xB} e^{(s₂/2)xA}`, and `S₄(x) S₄(−x) = I`;
(b) `s₂` is the only real solution of `4s³ + (1 − 4s)³ = 0`, and
`0.414490771794375 ≤ s₂ < 0.414490771794376`;
(c) `S₄` is a fourth-order approximant: `S₄(x) = e^{x(A+B)} + O(x⁵)`;
(d) the product does not go into the "past": the cumulative times `s₂, 2s₂, 1 − 2s₂, 1 − s₂`
after the successive `S₂` factors (in units of `x`) all lie in `[0, 1]`. -/
theorem eq_43_45 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    (∀ x : ℝ,
      S4 A B x = exp ((s2 / 2 * x) • A) * exp ((s2 * x) • B) * exp ((s2 * x) • A) *
        exp ((s2 * x) • B) * exp (((1 - 3 * s2) / 2 * x) • A) * exp (((1 - 4 * s2) * x) • B) *
        exp (((1 - 3 * s2) / 2 * x) • A) * exp ((s2 * x) • B) * exp ((s2 * x) • A) *
        exp ((s2 * x) • B) * exp ((s2 / 2 * x) • A) ∧
      S4 A B x * S4 A B (-x) = 1) ∧
    (4 * s2 ^ 3 + (1 - 4 * s2) ^ 3 = 0 ∧ ∀ s : ℝ, 4 * s ^ 3 + (1 - 4 * s) ^ 3 = 0 → s = s2) ∧
    ((0.414490771794375 : ℝ) ≤ s2 ∧ s2 < 0.414490771794376) ∧
    ((fun x : ℝ => S4 A B x - exp (x • (A + B))) =O[𝓝 0] fun x => x ^ 5) ∧
    ∀ c ∈ [s2, 2 * s2, 1 - 2 * s2, 1 - s2], 0 ≤ c ∧ c ≤ 1 := by sorry

end ExpProductFormula
