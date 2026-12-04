-- Prove2me | Theorems.hex_6e.hex_64.Thm_FractionalTorusHeatTrace_optimal_scale_split_nonasymptotic_bound
-- name    : FractionalTorusHeatTrace.optimal_scale_split_nonasymptotic_bound
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-01T08:16:12.959379+00:00
-- url     : https://prove2.me/theorems/6e6485b1-b1d0-5ec5-a76d-541ccf557f2e
-- title:
--   Optimal scale balancing at $u_0^*(t)$ and uniform non-asymptotic Weyl remainder bound
-- statement:
--   Let $d \ge 1$, let $\Lambda \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice, and set $\ell_\Lambda = \ell_{\min}(\Lambda)$, $\ell_{\Lambda^*} = \ell_{\min}(\Lambda^*)$, and $u_0^*(t) = \frac{\ell_\Lambda}{4\pi\ell_{\Lambda^*}} t^{-2/\alpha}$ for $\alpha \in (0, 2)$ and $t > 0$. Then the Gaussian lattice factors $G_{\mathrm{spatial}}(\Lambda)$ and $G_{\mathrm{spec}}(\Lambda)$ converge unconditionally, both split remainder integrands are $\mu_{\alpha/2}$-integrable, the spatial and spectral lattice remainders satisfy uniform bounds governed by $e^{-\pi \ell_\Lambda \ell_{\Lambda^*}}$, and
--
--   $$\left|\mathcal{Z}_{\Lambda,\alpha}(t) - \operatorname{vol}(\mathbb{T}^d)\frac{2\,\Gamma(d/\alpha)}{(4\pi)^{d/2}\,\alpha\,\Gamma(d/2)}\,t^{-d/\alpha}\right| \le \Bigl(\operatorname{vol}(\mathbb{T}^d)\left(\tfrac{\ell_{\Lambda^*}}{\ell_\Lambda}\right)^{d/2} P_{\mathrm{peak}}(d,\Lambda)\,G_{\mathrm{spatial}}(\Lambda) + G_{\mathrm{spec}}(\Lambda)\min\!\left(1, 2\left(\tfrac{4\pi\ell_{\Lambda^*}}{\ell_\Lambda}\right)^{\alpha/2} t\right)\Bigr)e^{-\pi\ell_\Lambda\ell_{\Lambda^*}} + \left(1 + \operatorname{vol}(\mathbb{T}^d)\left(\tfrac{\ell_{\Lambda^*}}{\ell_\Lambda}\right)^{d/2}\right)\min\!\left(1, 2\left(\tfrac{4\pi\ell_{\Lambda^*}}{\ell_\Lambda}\right)^{\alpha/2} t\right)$$
--
--   holds uniformly for all $t > 0$ and all $\alpha \in (0, 2)$.
--
--   This gives a non-asymptotic, geometry-explicit error bound valid across all small and large times.
--
--   **Formalization Note** Both `IntegrableOn` hypotheses on `Set.Ioo 0 u₀` and `Set.Ici u₀` are included explicitly alongside the inequality bounds.
-- source:
--   Open Problem target (Part 3): Uniform Scale-Split Trace Formula on Flat Tori

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

theorem optimal_scale_split_nonasymptotic_bound
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ)
    (t : ℝ) (ht : 0 < t) :
    let u₀ := optimalScaleCutoff Λ α t
    let lΛ := shortestNonzeroLength Λ
    let lDual := shortestNonzeroLength (dualLattice Λ)
    Summable (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      Real.exp (-Real.pi * (lDual / lΛ) * (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lΛ ^ 2))) ∧
    Summable (fun k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      Real.exp (-Real.pi * (lΛ / lDual) * (‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lDual ^ 2))) ∧
    IntegrableOn (fun u : ℝ =>
      torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
        dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) (Set.Ioo 0 u₀) μ ∧
    IntegrableOn (fun u : ℝ =>
      spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) (Set.Ici u₀) μ ∧
    (∫ u in Set.Ioo 0 u₀,
      torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
        dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ ≤
      torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) *
        spatialPeakFactor d Λ * spatialGaussianFactor Λ *
        Real.exp (-Real.pi * lΛ * lDual)) ∧
    (∫ u in Set.Ici u₀,
      spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ ≤
      spectralGaussianFactor Λ * Real.exp (-Real.pi * lΛ * lDual) *
        min 1 (2 * (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t)) ∧
    |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t| ≤
      (torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) *
          spatialPeakFactor d Λ * spatialGaussianFactor Λ +
        spectralGaussianFactor Λ *
          min 1 (2 * (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t)) *
        Real.exp (-Real.pi * lΛ * lDual) +
      (1 + torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2)) *
        min 1 (2 * (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t) := by sorry

end FractionalTorusHeatTrace
