-- Prove2me | Theorems.hex_60.hex_4a.Thm_BosonicResources_gaussian_integrable_posDef
-- name    : BosonicResources.gaussian_integrable_posDef
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T07:45:08.912792+00:00
-- url     : https://prove2.me/theorems/604abd19-42ab-52b4-a2e1-6b925f638c2b
-- title:
--   If $e^{-x^TAx}$ is integrable on $\mathbb R^d$ then the symmetric matrix $A$ is positive definite
-- statement:
--   Let $\iota$ be a finite index set and let $A$ be a real symmetric matrix on $\iota$. If the function
--
--   $$
--   x\;\longmapsto\;\exp\!\big(-x^{T}Ax\big)
--   $$
--
--   is integrable on $\mathbb R^{\iota}$ with respect to Lebesgue measure, then $A$ is positive definite.
--
--   This is the converse of the integrability of Gaussian functions, and the multivariate form of the one-dimensional fact that $x\mapsto e^{-bx^{2}}$ is integrable on $\mathbb R$ if and only if $b>0$. It is used to show that the covariance matrix of a Gaussian quantum state is positive definite: the modulus squared of its characteristic function is a function of this form, and it is integrable by the Parseval identity for the Weyl transform.
--
--   **Formalization Note** Symmetry is `A.IsSymm`; the quadratic form is `x ⬝ᵥ (A *ᵥ x)` and the integral is over `ι → ℝ` with its product Lebesgue measure. For the empty index set the statement is trivially true.
-- source:
--   Multivariate form of Mathlib's `integrable_exp_neg_mul_sq_iff` (Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean, https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean): x ↦ exp(−b x²) is integrable on ℝ iff 0 < b; cf. Gaussian integral, Wikipedia, https://en.wikipedia.org/wiki/Gaussian_integral#n-dimensional_and_functional_generalization (hypothesis "A is a symmetric positive-definite ... matrix")

import Mathlib

open MeasureTheory
open scoped Matrix

namespace BosonicResources

/-- **An integrable Gaussian-type function has a positive definite quadratic form.**
For a finite index set `ι` and a real symmetric matrix `A` on `ι`: if `x ↦ exp(−xᵀAx)` is integrable on `ℝ^ι`
(Lebesgue measure), then `A` is positive definite. -/
theorem gaussian_integrable_posDef {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (hint : Integrable (fun x : ι → ℝ => Real.exp (-(x ⬝ᵥ (A *ᵥ x))))) :
    A.PosDef := by sorry

end BosonicResources
