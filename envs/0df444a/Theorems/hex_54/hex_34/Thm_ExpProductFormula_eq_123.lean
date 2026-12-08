-- Prove2me | Theorems.hex_54.hex_34.Thm_ExpProductFormula_eq_123
-- name    : ExpProductFormula.eq_123
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:52.347473+00:00
-- url     : https://prove2.me/theorems/54345e32-bf45-54c4-9fdf-b077b8699e26
-- title:
--   Eq. (123): the exponent of e^{p₁xA}e^{p₂xB}⋯e^{p₆xB} to third order under p₁ + p₃ + p₅ = 1 = p₂ + p₄ + p₆
-- statement:
--   For $A,B$ in a complete normed real algebra and real $p_1,\dots,p_6$ with $p_1+p_3+p_5=1=p_2+p_4+p_6$ (116), and $q,r,s$ of (118)–(120): as $x\to0$, (a) $e^{p_1xA}e^{p_2xB}e^{p_3xA}e^{p_4xB}e^{p_5xA}e^{p_6xB}=e^{\Phi_3(x)}+O(x^4)$ and (b) its logarithm is $\Phi_3(x)+O(x^4)$, where $\Phi_3(x)=x(A+B)+\frac{x^2}2(1-2q)\delta_AB+\frac{x^3}{3!}[(\frac12-3r)\delta_A^2B+(\frac12-3s)\delta_B^2A]$, $\delta_AB=[A,B]$, $\delta_A^2B=[A,[A,B]]$, $\delta_B^2A=[B,[B,A]]$.
--
--   Differences from the source:
--   - reading: arbitrary operators A, B ("with some commutation relation [A, B] ≠ 0") → arbitrary elements of any complete normed algebra over ℝ (matrices of any size, bounded operators on a Banach space); no commutation hypothesis; reason: standing assumption p. 1: exp must be a convergent power series, so the operators are bounded; [A, B] ≠ 0 only says the operators need not commute, and every claim also holds for commuting A, B
--   - encoding: remainder inside the exponent, e^{X(x) + O(x^k)} → product form e^{X(x)} + O(x^k), as Asymptotics.IsBigO at 𝓝 0 against x^k; reason: X(x) → X(0) and exp is a local diffeomorphism near X(0) with locally Lipschitz inverse, so both forms are equivalent
--   - reading: (123) derived after (116) → p₁ + p₃ + p₅ = 1 and p₂ + p₄ + p₆ = 1 as hypotheses; reason: the derivation fixes the first-order term by (116); without it the exponent starts with (p₁+p₃+p₅)xA + (p₂+p₄+p₆)xB
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (123), p. 16

import Mathlib
import Definitions.hex_c0.hex_d6.Def_ExpProductFormula_Splitting
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper
import Definitions.hex_0f.hex_57.Def_ExpProductFormula_Products

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology

namespace ExpProductFormula

/-- Eq. (123) (arXiv:math-ph/0506007v1, p. 16). Let `𝔸` be a complete normed real algebra,
`A, B ∈ 𝔸`, and `p₁, …, p₆` real (`p 0, …, p 5`) with `p₁ + p₃ + p₅ = 1 = p₂ + p₄ + p₆`
(Eq. (116)). With `q, r, s` of Eqs. (118)–(120), the exponent `Φ(x)` of
`e^{p₁xA}e^{p₂xB}e^{p₃xA}e^{p₄xB}e^{p₅xA}e^{p₆xB} = e^{Φ(x)}` (Eq. (112)) is
`Φ(x) = x(A+B) + (x²/2)(1 − 2q)δ_A B + (x³/3!)[(1/2 − 3r)δ_A²B + (1/2 − 3s)δ_B²A] + O(x⁴)`
(`δ_A B = [A,B]`, `δ_A²B = [A,[A,B]]`, `δ_B²A = [B,[B,A]]`); as `x → 0`:
(a) the product equals `e^{x(A+B) + (x²/2)(1−2q)[A,B] + (x³/6)[…]} + O(x⁴)`;
(b) its logarithm (power series around `1`) equals the same exponent `+ O(x⁴)`. -/
theorem eq_123 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸)
    (p : Fin 6 → ℝ) (h1 : p 0 + p 2 + p 4 = 1) (h2 : p 1 + p 3 + p 5 = 1) :
    ((fun x : ℝ => sixProd A B p x -
        exp (x • (A + B) + (x ^ 2 / 2 * (1 - 2 * qPoly p)) • comm A B +
          (x ^ 3 / 6) • ((1 / 2 - 3 * rPoly p) • comm A (comm A B) +
            (1 / 2 - 3 * sPoly p) • comm B (comm B A))))
      =O[𝓝 0] fun x => x ^ 4) ∧
    ((fun x : ℝ => logOne ℝ (sixProd A B p x) -
        (x • (A + B) + (x ^ 2 / 2 * (1 - 2 * qPoly p)) • comm A B +
          (x ^ 3 / 6) • ((1 / 2 - 3 * rPoly p) • comm A (comm A B) +
            (1 / 2 - 3 * sPoly p) • comm B (comm B A))))
      =O[𝓝 0] fun x => x ^ 4) := by sorry

end ExpProductFormula
