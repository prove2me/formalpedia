-- Prove2me | Theorems.hex_5d.hex_12.Thm_ParallelDiffusionLB_NearIsotropic_infra_score_uniform
-- name    : ParallelDiffusionLB.NearIsotropic.infra_score_uniform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:35:56.296029+00:00
-- url     : https://prove2.me/theorems/5d1216ad-d8a4-454d-8163-c5f828031f99
-- title:
--   Tweedie formula for a finite equal-weight Gaussian mixture
-- statement:
--   Let $C\subset\mathbb R^d$ be finite and nonempty and $\tau>0$. The function $x\mapsto\log p(x)$, where $p(x)=\int\varphi_\tau(x-y)\,\mathrm{Unif}(C)(dy)$, is differentiable at every point, and its gradient (the score) is
--   $$s(x)=\frac{1}{\tau^2}\Big(\frac{\sum_{c\in C}\varphi_\tau(x-c)\,c}{\sum_{c\in C}\varphi_\tau(x-c)}-x\Big),$$
--   i.e. $\tau^{-2}$ times the posterior mean of the center given $Y+\tau Z=x$ minus $x$.
--
--   This explicit form drives all score bounds of the construction.
--
--   **Formalization Note.** Measures on Euclidean spaces carry their Borel $\sigma$-algebras; `uniformFinset C` is the equal-weight law on a finite set, `smoothLaw μ τ` is the law of $Y+\tau Z$ and `smoothDensity μ τ` its explicit Gaussian-convolution density.
-- source:
--   Wang–Kou, Lower Bounds for Parallel Diffusion Sampling, STOC 2027 submission #660, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/660.pdf, §2.3 (Tweedie's formula) p. 6 and Lemma A.3 eq. (19), p. 21

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace ParallelDiffusionLB.NearIsotropic
theorem infra_score_uniform {d : ℕ} (C : Finset (E d)) (hC : C.Nonempty) (τ : ℝ) (hτ : 0 < τ)
    (x : E d) :
    HasGradientAt (fun x => Real.log (smoothDensity (uniformFinset C) τ x))
      (score (uniformFinset C) τ x) x ∧
    score (uniformFinset C) τ x = (τ ^ 2)⁻¹ •
      ((∑ c ∈ C, gaussianDensity d τ (x - c))⁻¹ • (∑ c ∈ C, gaussianDensity d τ (x - c) • c) - x) := by sorry
end ParallelDiffusionLB.NearIsotropic
