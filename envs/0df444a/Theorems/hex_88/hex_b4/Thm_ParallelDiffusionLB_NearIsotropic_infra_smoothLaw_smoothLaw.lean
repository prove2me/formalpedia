-- Prove2me | Theorems.hex_88.hex_b4.Thm_ParallelDiffusionLB_NearIsotropic_infra_smoothLaw_smoothLaw
-- name    : ParallelDiffusionLB.NearIsotropic.infra_smoothLaw_smoothLaw
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:36:27.217211+00:00
-- url     : https://prove2.me/theorems/88b48cd0-489d-4979-8573-3b646e3ead7a
-- title:
--   Gaussian smoothing composes: $(\mu^{(\gamma)})^{(\sigma)}=\mu^{(\sqrt{\gamma^2+\sigma^2})}$
-- statement:
--   Let $\mu$ be a probability measure on $\mathbb R^d$ and $\gamma,\sigma\ge0$. If $Y\sim\mu$ and $Z_1,Z_2\sim N(0,I_d)$ are independent, then $(Y+\gamma Z_1)+\sigma Z_2$ has the same law as $Y+\sqrt{\gamma^2+\sigma^2}\,Z$ with $Z\sim N(0,I_d)$ independent of $Y$:
--   $$\big(\mu^{(\gamma)}\big)^{(\sigma)}=\mu^{(\sqrt{\gamma^2+\sigma^2})}.$$
--   Thus an oracle query at additional noise $\sigma$ on a target smoothed at $\gamma$ sees the total noise level $\tau=\sqrt{\gamma^2+\sigma^2}$.
--
--   **Formalization Note.** Measures on Euclidean spaces carry their Borel $\sigma$-algebras; `uniformFinset C` is the equal-weight law on a finite set, `smoothLaw μ τ` is the law of $Y+\tau Z$ and `smoothDensity μ τ` its explicit Gaussian-convolution density.
-- source:
--   Wang–Kou, Lower Bounds for Parallel Diffusion Sampling, STOC 2027 submission #660, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/660.pdf, §3 Construction, p. 8 ("$(\pi^S)^{(\sigma)}=\pi^S_{\sqrt{\gamma^2+\sigma^2}}$") and eq. (11), p. 18

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace ParallelDiffusionLB.NearIsotropic
theorem infra_smoothLaw_smoothLaw {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ]
    (γ σ : ℝ) (hγ : 0 ≤ γ) (hσ : 0 ≤ σ) :
    smoothLaw (smoothLaw μ γ) σ = smoothLaw μ (Real.sqrt (γ ^ 2 + σ ^ 2)) := by sorry
end ParallelDiffusionLB.NearIsotropic
