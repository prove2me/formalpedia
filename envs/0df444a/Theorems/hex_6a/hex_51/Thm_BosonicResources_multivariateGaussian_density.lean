-- Prove2me | Theorems.hex_6a.hex_51.Thm_BosonicResources_multivariateGaussian_density
-- name    : BosonicResources.multivariateGaussian_density
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T10:36:58.49386+00:00
-- url     : https://prove2.me/theorems/6a510087-0df0-4a39-b805-e97e8e8f25d0
-- title:
--   Density of a non-degenerate multivariate Gaussian measure: $\mathcal N(\mu,S)$ has density $((2\pi)^d\det S)^{-1/2}e^{-\frac12(x-\mu)^TS^{-1}(x-\mu)}$
-- statement:
--   Let $\iota$ be a finite index set with $d$ elements, $\mu\in\mathbb R^{\iota}$, and $S$ a real symmetric positive definite matrix on $\iota$. Then the Gaussian probability measure $\mathcal N(\mu,S)$ on $\mathbb R^{\iota}$ with mean $\mu$ and covariance matrix $S$ is absolutely continuous with respect to Lebesgue measure, with density
--
--   $$
--   x\;\longmapsto\;\frac{1}{\sqrt{(2\pi)^{d}\det S}}\;\exp\!\Big(-\frac12\,(x-\mu)^{T}S^{-1}(x-\mu)\Big).
--   $$
--
--   This is the density of the multivariate normal distribution in the non-degenerate case. It connects the measure-theoretic definition of Gaussian measures with explicit Gaussian integrals, and is used to compare Gaussian measures (likelihood ratios, $\chi^2$ divergences) and to identify the outcome law of a Gaussian quantum measurement, whose density is computed from an overlap of Gaussian states.
--
--   **Formalization Note** $\mathcal N(\mu,S)$ is Mathlib's `ProbabilityTheory.multivariateGaussian μ S`, defined as the image of the standard Gaussian under $x\mapsto\mu+\sqrt S\,x$; the statement is the equality of measures `multivariateGaussian μ S = volume.withDensity (…)` on `EuclideanSpace ℝ ι`, the density being given as an extended non-negative real through `ENNReal.ofReal`.
-- source:
--   Multivariate normal distribution, Wikipedia, https://en.wikipedia.org/wiki/Multivariate_normal_distribution#Non-degenerate_case, section "Density function", subsection "Non-degenerate case": "The multivariate normal distribution is said to be "non-degenerate" when the symmetric covariance matrix Σ is positive definite. In this case the distribution has density" f_X(x_1,…,x_k) = exp(−½ (x−μ)ᵀ Σ⁻¹ (x−μ)) / sqrt((2π)^k |Σ|)

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace BosonicResources

/-- **Density of a non-degenerate multivariate Gaussian measure.**
For a finite index set `ι` with `d` elements, a mean `µ ∈ ℝ^ι` and a real symmetric positive definite covariance
matrix `S`, the Gaussian measure `N(µ, S)` on `ℝ^ι` (Mathlib's `multivariateGaussian`) is absolutely continuous with
respect to Lebesgue measure, with density

`x ↦ ((2π)^d det S)^{-1/2} exp(−½ (x − µ)ᵀ S⁻¹ (x − µ))`.

**Formalization Note.** `multivariateGaussian µ S` is defined in Mathlib as the image of the standard Gaussian under
`x ↦ µ + √S x`; this statement identifies it with the measure given by the usual density. The ambient space is
`EuclideanSpace ℝ ι` with its Lebesgue (volume) measure. -/
theorem multivariateGaussian_density {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (hS : S.PosDef) :
    multivariateGaussian μ S =
      (volume : Measure (EuclideanSpace ℝ ι)).withDensity (fun x =>
        ENNReal.ofReal (1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * S.det) *
          Real.exp (-(1 / 2) * ((WithLp.ofLp x - WithLp.ofLp μ) ⬝ᵥ
            (S⁻¹ *ᵥ (WithLp.ofLp x - WithLp.ofLp μ)))))) := by sorry

end BosonicResources
