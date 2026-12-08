-- Prove2me | Theorems.hex_69.hex_2b.Thm_ExpProductFormula_eq_124_128
-- name    : ExpProductFormula.eq_124_128
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:16.712512+00:00
-- url     : https://prove2.me/theorems/692b38c7-3a46-555e-ba57-88d4a7ae84f2
-- title:
--   Eqs. (124)–(128): the order conditions p₁+p₃+p₅ = 1, p₂+p₄+p₆ = 1, 2q = 1, 6r = 1, 6s = 1 give third-order formulas
-- statement:
--   Let $p_1,\dots,p_6$ be real. (a) If $p_1+p_3+p_5=1$ (124), $p_2+p_4+p_6=1$ (125) and $2q=2(p_2p_3+p_2p_5+p_4p_5)=1$ (126), then $6r=3(p_1+2p_3p_4p_5)$ and $6s=3(2p_2p_3p_4+p_6)$ (the middle equalities of (127)–(128)). (b) If $p$ solves (124)–(128), then for $A,B$ in any complete normed real algebra $e^{p_1xA}e^{p_2xB}e^{p_3xA}e^{p_4xB}e^{p_5xA}e^{p_6xB}=e^{x(A+B)}+O(x^4)$ as $x\to0$.
--
--   Differences from the source:
--   - reading: arbitrary operators A, B ("with some commutation relation [A, B] ≠ 0") → arbitrary elements of any complete normed algebra over ℝ (matrices of any size, bounded operators on a Banach space); no commutation hypothesis; reason: standing assumption p. 1: exp must be a convergent power series, so the operators are bounded; [A, B] ≠ 0 only says the operators need not commute, and every claim also holds for commuting A, B
--   - encoding: remainder inside the exponent, e^{X(x) + O(x^k)} → product form e^{X(x)} + O(x^k), as Asymptotics.IsBigO at 𝓝 0 against x^k; reason: X(x) → X(0) and exp is a local diffeomorphism near X(0) with locally Lipschitz inverse, so both forms are equivalent
--   - reading: "putting the second- and third-order terms to zero" → solutions of (124)–(128) give products equal to e^{x(A+B)} + O(x⁴); reason: this is the purpose of the equations (Eq. (66)); the converse (necessity) is not stated by the paper as a separate claim
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (124)–(128), p. 16

import Mathlib
import Definitions.hex_0f.hex_57.Def_ExpProductFormula_Products

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology

namespace ExpProductFormula

/-- Eqs. (124)–(128) (arXiv:math-ph/0506007v1, p. 16). Putting the second- and third-order terms
of Eq. (123) to zero gives the simultaneous equations
`p₁ + p₃ + p₅ = 1`, `p₂ + p₄ + p₆ = 1`, `2q = 2(p₂p₃ + p₂p₅ + p₄p₅) = 1`,
`6r = 3(p₁ + 2p₃p₄p₅) = 1`, `6s = 3(2p₂p₃p₄ + p₆) = 1` (paper's `pᵢ` is `p (i − 1)`):
(a) under (124), (125) and (126), `6r = 3(p₁ + 2p₃p₄p₅)` and `6s = 3(2p₂p₃p₄ + p₆)`;
(b) every real solution of (124)–(128) gives a third-order approximant: for `A, B` in any
complete normed real algebra, `e^{p₁xA}e^{p₂xB}⋯e^{p₆xB} = e^{x(A+B)} + O(x⁴)` as `x → 0`. -/
theorem eq_124_128 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    (∀ p : Fin 6 → ℝ, p 0 + p 2 + p 4 = 1 → p 1 + p 3 + p 5 = 1 → 2 * qPoly p = 1 →
      6 * rPoly p = 3 * (p 0 + 2 * p 2 * p 3 * p 4) ∧
        6 * sPoly p = 3 * (2 * p 1 * p 2 * p 3 + p 5)) ∧
    ∀ p : Fin 6 → ℝ, OrderConditions p →
      (fun x : ℝ => sixProd A B p x - exp (x • (A + B))) =O[𝓝 0] fun x => x ^ 4 := by sorry

end ExpProductFormula
