-- Prove2me | Theorems.hex_a4.hex_b0.Thm_RoughSurfaceScattering_itp_small_domain_l2_uniform
-- name    : RoughSurfaceScattering.itp_small_domain_l2_uniform
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T14:51:26.596163+00:00
-- url     : https://prove2.me/theorems/a4b06bf4-00a6-5619-a991-7f448dd07a2d
-- title:
--   L2 estimate for the interior transmission problem on every sufficiently small domain
-- statement:
--   Let $f\in BC^{1,1}\cap C^{2,\lambda}$, $x_0=(s_0,f(s_0))$, and let $k_1,k_2>0$ with $k_1\ne k_2$. There is $\delta_1>0$ such that the following holds for every $0<\delta<\delta_1$ and every bounded $C^{2,\lambda}$ domain $D_0$ with $B_{2\delta}(x_0)\cap D^-\subseteq D_0\subseteq D^-\cap B_{3\delta}(x_0)$. There is $C$ such that for all $V,W\in C^2(D_0)$ which
--   - satisfy $\Delta V+k_1^2V=0$ and $\Delta W+k_2^2W=0$ in $D_0$,
--   - are $C^1$ up to $\overline{D_0}\cap B_{2\delta}(x_0)$, and
--   - satisfy $V=W$ and $\partial_nV=\partial_nW$ on $\Gamma\cap B_{2\delta}(x_0)$,
--
--   we have
--   $$\|V\|_{L^2(D_0)}+\|W\|_{L^2(D_0)}\le C\big(\|V\|_{H^1(D_0\setminus\overline B_{3\delta/2}(x_0))}+\|W\|_{H^1(D_0\setminus\overline B_{3\delta/2}(x_0))}\big).$$
--   *Proof (paper / [9]).* Since $D_0\subseteq B_{3\delta}(x_0)$ is small, $k_1^2$ and $k_2^2$ are not transmission eigenvalues of $D_0$: these eigenvalues scale like $\operatorname{diam}(D_0)^{-2}$. The interior transmission problem (6.3) is then well posed with the a priori estimate of [9]. The Cauchy-data mismatch is supported on $\partial D_0\setminus\Gamma$, away from $\overline B_{3\delta/2}(x_0)$, and its trace norms are controlled by the $H^1$ norms there.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 6.1, p. 24 ('we can let D_0 be sufficiently small such that the problem (6.3) is well-posed'), with the well-posedness and a priori estimate of the interior transmission problem from [9] (Cakoni, Colton, Haddar, Inverse Scattering Theory and Transmission Eigenvalues), transmission eigenvalues of small domains being large.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Theorem 6.1 (proof, case `μ = 1`, problem (6.3)): for every sufficiently small `C^{2,λ}`
domain `D₀` near `x₀ ∈ Γ` (with `B_{2δ}(x₀) ∩ D^- ⊆ D₀ ⊆ D^- ∩ B_{3δ}(x₀)`), the interior
transmission problem with wavenumbers `k₁ ≠ k₂` is well posed, which gives an `L²(D₀)` bound by the
`H¹` norms away from `x₀`, where the Cauchy data need not match. -/
theorem itp_small_domain_l2_uniform (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (lam : ℝ)
    (hlam : 0 < lam ∧ lam ≤ 1) (hf' : IsC2Lambda lam f) (s0 k1 k2 : ℝ) (hk1 : 0 < k1)
    (hk2 : 0 < k2) (hk : k1 ≠ k2) :
    ∃ δ1 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ1 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
        D0 ⊆ Metric.ball (gpt f s0) (3 * δ) →
        ∃ C : ℝ, ∀ (V W : R2 → ℂ) (DV DW : R2 → (R2 →L[ℝ] ℂ)),
          ContDiffOn ℝ 2 V D0 → ContDiffOn ℝ 2 W D0 →
          IsHelmholtzOn D0 k1 V → IsHelmholtzOn D0 k2 W →
          IsC1On (closure D0 ∩ Metric.ball (gpt f s0) (2 * δ)) V DV →
          IsC1On (closure D0 ∩ Metric.ball (gpt f s0) (2 * δ)) W DW →
          (∀ s, gpt f s ∈ Metric.ball (gpt f s0) (2 * δ) → V (gpt f s) = W (gpt f s) ∧
            DV (gpt f s) (normal f s) = DW (gpt f s) (normal f s)) →
          l2Norm D0 V + l2Norm D0 W ≤ ENNReal.ofReal C *
            (h1Norm (D0 \ Metric.closedBall (gpt f s0) (3 * δ / 2)) V +
              h1Norm (D0 \ Metric.closedBall (gpt f s0) (3 * δ / 2)) W) := by
  sorry

end RoughSurfaceScattering
