-- Prove2me | Theorems.hex_82.hex_da.Thm_ExpProductFormula_eq_73_75
-- name    : ExpProductFormula.eq_73_75
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:20.243454+00:00
-- url     : https://prove2.me/theorems/82daa0d0-b218-5f13-a75f-43ba1304a29e
-- title:
--   Eqs. (73)–(75): d(A²)/dA = 2A − δ_A, and the example A = xB + x²C
-- statement:
--   For $A,B,C$ in a complete normed real algebra: (a) the Fréchet derivative of $X\mapsto X^2$ at $A$ is the hyperoperator $2A-\delta_A$ (i.e. $2L_A-\delta_A$), Eqs. (73)–(74); (b) for $A(x)=xB+x^2C$, $(2A(x)-\delta_{A(x)})(B+2xC)=2xB^2+3x^2BC+3x^2CB+4x^3C^2$ (Eq. (75)); (c) this is $\frac d{dx}(xB+x^2C)^2$.
--
--   Differences from the source:
--   - encoding: an operator A inside a hyperoperator expression (e.g. 2A − δ_A, (A − δ_A)^n) → left multiplication L_A = lmul A : 𝔸 →L 𝔸 (so A − δ_A is right multiplication R_A); δ_A = ad A = L_A − R_A; reason: Sect. 5 convention (p. 11: hyperoperators act on dA); no instance changes
--   - reading: operator differential (70), norm limit uniform in dA → Fréchet derivative (HasFDerivAt); reason: p. 11: "the convergence of Eq. (70) is in the sense of the norm convergence which is uniform with respect to the arbitrary operator dA" is Fréchet differentiability
--   - encoding: operators → elements of a complete normed real algebra (complex algebras are real algebras); reason: Banach-algebra reading; no instance changes
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (73)–(75), p. 11

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

open NormedSpace

namespace ExpProductFormula

/-- Eqs. (73)–(75) (arXiv:math-ph/0506007v1, p. 11). Let `𝔸` be a complete normed real algebra.
(a) (Eqs. (73)–(74)) The operator differential of `A ↦ A²` at `A` is the hyperoperator
`2A − δ_A` (`2 L_A − δ_A`, with `L_A` left multiplication and `δ_A = [A, ·]`):
`d(A²) = (2A − δ_A) dA`.
(b) (Eq. (75)) For `A(x) = xB + x²C`, applying `2A(x) − δ_{A(x)}` to `dA(x)/dx = B + 2xC` gives
`2xB² + 3x²BC + 3x²CB + 4x³C²`,
(c) which is the derivative `d/dx (xB + x²C)²` obtained by straightforward algebra. -/
theorem eq_73_75 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B C : 𝔸) :
    HasFDerivAt (fun X : 𝔸 => X ^ 2) ((2 : ℝ) • lmul ℝ A - ad ℝ A) A ∧
    (∀ x : ℝ,
      ((2 : ℝ) • lmul ℝ (x • B + x ^ 2 • C) - ad ℝ (x • B + x ^ 2 • C)) (B + (2 * x) • C) =
        (2 * x) • B ^ 2 + (3 * x ^ 2) • (B * C) + (3 * x ^ 2) • (C * B) + (4 * x ^ 3) • C ^ 2) ∧
    ∀ x : ℝ, HasDerivAt (fun y : ℝ => (y • B + y ^ 2 • C) ^ 2)
      ((2 * x) • B ^ 2 + (3 * x ^ 2) • (B * C) + (3 * x ^ 2) • (C * B) + (4 * x ^ 3) • C ^ 2) x := by sorry

end ExpProductFormula
