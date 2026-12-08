-- Prove2me | Theorems.hex_89.hex_e2.Thm_ExpProductFormula_eq_39_42
-- name    : ExpProductFormula.eq_39_42
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:39.527103+00:00
-- url     : https://prove2.me/theorems/89e287e6-3977-5a5f-b5cd-b30f6125136e
-- title:
--   Eqs. (39)–(42): the triple-jump S(x) = S₂(sx)S₂((1−2s)x)S₂(sx) with s = 1/(2 − ∛2) is fourth order (corrected: x³ on the R₃ term of (41))
-- statement:
--   For $A,B$ in a complete normed real algebra and $S(x)=S_2(sx)S_2((1-2s)x)S_2(sx)$: (a) for all real $s,x$, $S(x)$ is the seven-factor product (40) and $S(x)S(-x)=I$; (b) for every real $s$, $S(x)=e^{x(A+B)+[2s^3+(1-2s)^3]x^3R_3}+O(x^5)$ (41); (c) $s=1/(2-\sqrt[3]2)$ is the only real root of $2s^3+(1-2s)^3=0$ and $1.351207191959657\le s<1.351207191959658$ (42); (d) for this $s$, $S(x)=e^{x(A+B)}+O(x^5)$; (e) $1-s<0$ (the middle step goes into the past).
--
--   Differences from the source:
--   - correction: last line of (41): e^{x(A+B)+[2s³+(1−2s)³]R₃+O(x⁵)} → e^{x(A+B)+[2s³+(1−2s)³]x³R₃} + O(x⁵); reason: typo: the second line of (41) and condition (42) show the factor x³ (the R₃ term of each S₂ factor scales as x³); without it the claim is false for s with 2s³ + (1−2s)³ ≠ 0 and [A,[A,B]] ≠ 0 (the x⁰ term would not vanish)
--   - reading: arbitrary operators A, B ("with some commutation relation [A, B] ≠ 0") → arbitrary elements of any complete normed algebra over ℝ (matrices of any size, bounded operators on a Banach space); no commutation hypothesis; reason: standing assumption p. 1: exp must be a convergent power series, so the operators are bounded; [A, B] ≠ 0 only says the operators need not commute, and every claim also holds for commuting A, B
--   - encoding: remainder inside the exponent, e^{X(x) + O(x^k)} → product form e^{X(x)} + O(x^k), as Asymptotics.IsBigO at 𝓝 0 against x^k; reason: X(x) → X(0) and exp is a local diffeomorphism near X(0) with locally Lipschitz inverse, so both forms are equivalent
--   - encoding: s = 1.351207191959657··· → 1.351207191959657 ≤ s < 1.351207191959658; reason: the decimal is a truncation (s = 1.3512071919596576…)
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (39)–(42), p. 7

import Mathlib
import Definitions.hex_c0.hex_d6.Def_ExpProductFormula_Splitting

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology

namespace ExpProductFormula

/-- Eqs. (39)–(42) (arXiv:math-ph/0506007v1, p. 7; corrected: the factor `x³` on the `R₃` term in
the last line of (41)). For `A, B` in a complete normed real algebra and
`S(x) = S₂(sx) S₂((1 − 2s)x) S₂(sx)`:
(a) for every real `s` and `x`, `S(x)` is the seven-factor product (40)
`e^{(s/2)xA} e^{sxB} e^{((1−s)/2)xA} e^{(1−2s)xB} e^{((1−s)/2)xA} e^{sxB} e^{(s/2)xA}`, and
`S(x) S(−x) = I`;
(b) for every real `s`, `S(x) = e^{x(A+B) + [2s³ + (1−2s)³]x³R₃} + O(x⁵)` with
`R₃ = −(1/24)[A,[A,B]] + (1/12)[B,[B,A]]` (Eq. (41));
(c) `s = 1/(2 − ∛2)` is the only real solution of `2s³ + (1 − 2s)³ = 0`, and
`1.351207191959657 ≤ s < 1.351207191959658` (Eq. (42));
(d) for this `s`, `S` is a fourth-order approximant: `S(x) = e^{x(A+B)} + O(x⁵)`;
(e) `1 − s < 0`: the middle step of (39) goes into the "past". -/
theorem eq_39_42 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    (∀ s x : ℝ,
      tripleS A B s x = exp ((s / 2 * x) • A) * exp ((s * x) • B) * exp (((1 - s) / 2 * x) • A) *
        exp (((1 - 2 * s) * x) • B) * exp (((1 - s) / 2 * x) • A) * exp ((s * x) • B) *
        exp ((s / 2 * x) • A) ∧
      tripleS A B s x * tripleS A B s (-x) = 1) ∧
    (∀ s : ℝ, (fun x : ℝ => tripleS A B s x -
        exp (x • (A + B) + (x ^ 3 * (2 * s ^ 3 + (1 - 2 * s) ^ 3)) • R3 A B))
        =O[𝓝 0] fun x => x ^ 5) ∧
    (2 * sTriple ^ 3 + (1 - 2 * sTriple) ^ 3 = 0 ∧
      ∀ s : ℝ, 2 * s ^ 3 + (1 - 2 * s) ^ 3 = 0 → s = sTriple) ∧
    ((1.351207191959657 : ℝ) ≤ sTriple ∧ sTriple < 1.351207191959658) ∧
    ((fun x : ℝ => tripleS A B sTriple x - exp (x • (A + B))) =O[𝓝 0] fun x => x ^ 5) ∧
    1 - sTriple < 0 := by sorry

end ExpProductFormula
