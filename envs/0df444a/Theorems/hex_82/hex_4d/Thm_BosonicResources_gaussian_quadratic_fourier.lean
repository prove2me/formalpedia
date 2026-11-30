-- Prove2me | Theorems.hex_82.hex_4d.Thm_BosonicResources_gaussian_quadratic_fourier
-- name    : BosonicResources.gaussian_quadratic_fourier
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T07:42:42.175642+00:00
-- url     : https://prove2.me/theorems/824da856-451b-4182-b23f-b518b80710a4
-- title:
--   Fourier transform of a Gaussian with a positive definite quadratic form: $\int e^{-\frac12x^TAx+ib\cdot x}dx=\sqrt{(2\pi)^d/\det A}\,e^{-\frac12b^TA^{-1}b}$
-- statement:
--   Let $\iota$ be a finite index set with $d$ elements, let $A$ be a real symmetric positive definite matrix on $\iota$, and let $b\in\mathbb R^{\iota}$. Then the function $x\mapsto\exp\!\big(-\tfrac12x^{T}Ax+i\,b\cdot x\big)$ is integrable on $\mathbb R^{\iota}$ with respect to Lebesgue measure, and
--
--   $$
--   \int_{\mathbb R^{\iota}}\exp\!\Big(-\frac12\,x^{T}Ax+i\,b\cdot x\Big)\,dx\;=\;\sqrt{\frac{(2\pi)^{d}}{\det A}}\;\exp\!\Big(-\frac12\,b^{T}A^{-1}b\Big).
--   $$
--
--   This is the multivariate Gaussian integral with a linear term, in its Fourier form: up to the normalisation $\sqrt{(2\pi)^d/\det A}$ it is the characteristic function of the centred Gaussian distribution with precision matrix $A$. It is the computation behind overlap and fidelity formulas for Gaussian quantum states, whose characteristic functions are Gaussian.
--
--   **Formalization Note** The source states the formula with a real linear term $b^{T}x$, where the right-hand side has $\exp(+\tfrac12b^{T}A^{-1}b)$; here the linear term is $i\,b\cdot x$ with $b$ real, which changes the sign in the exponent. The quadratic form is `x ⬝ᵥ (A *ᵥ x)`, the integral is over `ι → ℝ` with its product Lebesgue measure, and the right-hand side is a real number cast to $\mathbb C$.
-- source:
--   Gaussian integral, Wikipedia, https://en.wikipedia.org/wiki/Gaussian_integral#n-dimensional_with_linear_term, section "n-dimensional with linear term": for A symmetric positive-definite, ∫ exp(−½ xᵀAx + bᵀx) dⁿx = sqrt((2π)ⁿ/det A) exp(½ bᵀA⁻¹b); stated here with the linear term i b·x

import Mathlib

open MeasureTheory
open scoped Matrix

namespace BosonicResources

/-- **Fourier transform of a centred Gaussian function with a general positive definite quadratic form.**
For a finite index set `ι`, a real symmetric positive definite matrix `A` on `ι` and `b ∈ ℝ^ι`,

`∫_{ℝ^ι} exp(−½ xᵀAx + i b·x) dx = √((2π)^{|ι|} / det A) · exp(−½ bᵀA⁻¹b)`,

and the integrand is integrable.

**Formalization Note.** `dx` is Lebesgue measure on `ι → ℝ`. -/
theorem gaussian_quadratic_fourier {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (b : ι → ℝ) :
    Integrable (fun x : ι → ℝ =>
      Complex.exp (((-(1 / 2) * (x ⬝ᵥ (A *ᵥ x)) : ℝ) : ℂ) + Complex.I * ((b ⬝ᵥ x : ℝ) : ℂ))) ∧
    ∫ x : ι → ℝ,
        Complex.exp (((-(1 / 2) * (x ⬝ᵥ (A *ᵥ x)) : ℝ) : ℂ) + Complex.I * ((b ⬝ᵥ x : ℝ) : ℂ)) =
      ((Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / A.det) *
        Real.exp (-(1 / 2) * (b ⬝ᵥ (A⁻¹ *ᵥ b))) : ℝ) : ℂ) := by sorry

end BosonicResources
