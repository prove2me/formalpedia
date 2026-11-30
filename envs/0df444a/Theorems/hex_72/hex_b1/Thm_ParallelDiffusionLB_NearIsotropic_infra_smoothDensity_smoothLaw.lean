-- Prove2me | Theorems.hex_72.hex_b1.Thm_ParallelDiffusionLB_NearIsotropic_infra_smoothDensity_smoothLaw
-- name    : ParallelDiffusionLB.NearIsotropic.infra_smoothDensity_smoothLaw
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:36:15.29749+00:00
-- url     : https://prove2.me/theorems/72b16425-e58f-4084-814b-a8483ac402bd
-- title:
--   The smoothing density composes pointwise
-- statement:
--   Let $\mu$ be a finite measure on $\mathbb R^d$, $\gamma\ge0$ and $\sigma>0$. For every $x\in\mathbb R^d$,
--   $$\int \varphi_\sigma(x-w)\,\mu^{(\gamma)}(dw)=\int\varphi_{\sqrt{\gamma^2+\sigma^2}}(x-y)\,\mu(dy),$$
--   where $\mu^{(\gamma)}$ is the law of $Y+\gamma Z$ (pushforward of $\mu\otimes N(0,I_d)$) and $\varphi_s$ is the $N(0,s^2I_d)$ density. Equivalently, the convolution density of a smoothed law at additional noise $\sigma$ equals the convolution density of the original law at total noise $\sqrt{\gamma^2+\sigma^2}$, at every point (not only almost everywhere). Consequently the score of the target at additional noise $\sigma$ is the score of the center law at total noise $\tau$.
--
--   **Formalization Note.** Measures on Euclidean spaces carry their Borel $\sigma$-algebras; `uniformFinset C` is the equal-weight law on a finite set, `smoothLaw μ τ` is the law of $Y+\tau Z$ and `smoothDensity μ τ` its explicit Gaussian-convolution density.
-- source:
--   Wang–Kou, Lower Bounds for Parallel Diffusion Sampling, STOC 2027 submission #660, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/660.pdf, §3 Construction, p. 8 and eq. (11), p. 18

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace ParallelDiffusionLB.NearIsotropic
theorem infra_smoothDensity_smoothLaw {d : ℕ} (μ : Measure (E d)) [IsFiniteMeasure μ]
    (γ σ : ℝ) (hγ : 0 ≤ γ) (hσ : 0 < σ) (x : E d) :
    smoothDensity (smoothLaw μ γ) σ x = smoothDensity μ (Real.sqrt (γ ^ 2 + σ ^ 2)) x := by sorry
end ParallelDiffusionLB.NearIsotropic
