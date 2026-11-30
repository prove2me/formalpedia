-- Prove2me | Theorems.hex_49.hex_5b.Thm_ParallelDiffusionLB_NearIsotropic_infra_smoothLaw_density
-- name    : ParallelDiffusionLB.NearIsotropic.infra_smoothLaw_density
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:36:15.473468+00:00
-- url     : https://prove2.me/theorems/495b32b1-53c5-4b72-bcb0-a235a89d0909
-- title:
--   Gaussian smoothing of a finite uniform law has the explicit mixture density
-- statement:
--   Let $C\subset\mathbb R^d$ be a finite set and $\tau>0$. The law of $Y+\tau Z$, with $Y$ uniform on $C$ and $Z\sim N(0,I_d)$ independent, is absolutely continuous with respect to Lebesgue measure with density
--   $$p(x)=\frac1{|C|}\sum_{c\in C}\varphi_\tau(x-c),\qquad \varphi_\tau(u)=(2\pi\tau^2)^{-d/2}e^{-\|u\|^2/(2\tau^2)},$$
--   and this density coincides at every point with the convolution integral $\int\varphi_\tau(x-y)\,\mathrm{Unif}(C)(dy)$ used to define scores.
--
--   This identifies the smoothed codebook and target laws with explicit Gaussian mixtures, which is needed for relative-entropy and score computations.
--
--   **Formalization Note.** Measures on Euclidean spaces carry their Borel $\sigma$-algebras; `uniformFinset C` is the equal-weight law on a finite set, `smoothLaw μ τ` is the law of $Y+\tau Z$ and `smoothDensity μ τ` its explicit Gaussian-convolution density.
-- source:
--   Wang–Kou, Lower Bounds for Parallel Diffusion Sampling, STOC 2027 submission #660, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/660.pdf, §2.1 (Gaussian smoothing) p. 5 and eq. (18) p. 20

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace ParallelDiffusionLB.NearIsotropic
theorem infra_smoothLaw_density {d : ℕ} (C : Finset (E d)) (τ : ℝ) (hτ : 0 < τ) :
    smoothLaw (uniformFinset C) τ =
      volume.withDensity (fun x => ENNReal.ofReal (smoothDensity (uniformFinset C) τ x)) ∧
    ∀ x, smoothDensity (uniformFinset C) τ x =
      (C.card : ℝ)⁻¹ * ∑ c ∈ C, gaussianDensity d τ (x - c) := by sorry
end ParallelDiffusionLB.NearIsotropic
