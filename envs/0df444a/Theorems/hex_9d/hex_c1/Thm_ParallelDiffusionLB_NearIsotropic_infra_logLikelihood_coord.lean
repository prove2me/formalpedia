-- Prove2me | Theorems.hex_9d.hex_c1.Thm_ParallelDiffusionLB_NearIsotropic_infra_logLikelihood_coord
-- name    : ParallelDiffusionLB.NearIsotropic.infra_logLikelihood_coord
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:55:03.209028+00:00
-- url     : https://prove2.me/theorems/9dc1fb52-8ac0-5244-aba0-60691816cfea
-- title:
--   Coordinatewise form of the center-to-cube likelihood ratio
-- statement:
--   Let $\tau>0$, $q_\tau$ the density of $\mathrm{Unif}(\{\pm1\}^m)*N(0,\tau^2I_m)$, and $L_\tau(y,x)=\varphi_\tau(x-v_y)/q_\tau(x)$, $\ell_\tau=\log L_\tau$. Then:
--
--   1. $L_\tau(y,x)>0$ and, writing $\hat y_i=\pm1$ for the signs of $v_y$,
--   $$\ell_\tau(y,x)=\sum_{i=1}^m\Big(\log2-\log\big(1+e^{-2x_i\hat y_i/\tau^2}\big)\Big);$$
--   2. $\sum_{y}L_\tau(y,x)=2^m$, i.e. $E_{Y\sim U_m}L_\tau(Y,x)=1$;
--   3. for $m\ge1$, the per-coordinate information level is the one-dimensional quantity
--   $$\alpha_\tau=\frac1mE\,\ell_\tau(Y,Y+\tau Z)=E_{Z\sim N(0,1)}\Big[\log2-\log\big(1+e^{-2(1+\tau Z)/\tau^2}\big)\Big],$$
--   in particular independent of $m$; it equals $\mathrm{MI}(Y_0;Y_0+\tau Z_0)$ for a uniform sign $Y_0$.
--
--   **Formalization Note.** Measures on Euclidean spaces carry their Borel $\sigma$-algebras; `uniformFinset C` is the equal-weight law on a finite set, `smoothLaw μ τ` is the law of $Y+\tau Z$ and `smoothDensity μ τ` its explicit Gaussian-convolution density.
-- source:
--   Wang–Kou, Lower Bounds for Parallel Diffusion Sampling, STOC 2027 submission #660, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/660.pdf, Appendix A.2 (definitions of $L_\tau,\ell_\tau,\alpha_\tau$ and eq. (18)), p. 20 and eq. (5), p. 10

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace ParallelDiffusionLB.NearIsotropic
theorem infra_logLikelihood_coord (m : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    (∀ (y : Cube m) (x : E m), 0 < likelihood τ y x ∧
      logLikelihood τ y x = ∑ i, (Real.log 2 -
        Real.log (1 + Real.exp (-(2 * x i * (if y i then 1 else -1)) / τ ^ 2)))) ∧
    (∀ x : E m, ∑ y : Cube m, likelihood τ y x = 2 ^ m) ∧
    (1 ≤ m → informationLevel m τ =
      ∫ z, (Real.log 2 - Real.log (1 + Real.exp (-(2 * (1 + τ * z)) / τ ^ 2))) ∂(gaussianReal 0 1)) := by sorry
end ParallelDiffusionLB.NearIsotropic
