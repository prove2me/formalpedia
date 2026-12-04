-- Prove2me | Theorems.hex_bd.hex_bd.Thm_FractionalTorusHeatTrace_scale_split_dual_trace_identity
-- name    : FractionalTorusHeatTrace.scale_split_dual_trace_identity
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-01T08:16:04.374873+00:00
-- url     : https://prove2.me/theorems/bdbd1711-6a6d-5985-9147-87efac1c269f
-- title:
--   Exact scale-split dual trace identity for arbitrary cutoff $u_0 > 0$
-- statement:
--   For any $d \ge 1$, discrete full-rank lattice $\Lambda \subset \mathbb{R}^d$, $\alpha \in (0, 2)$, stable subordinator measure $\mu_{\alpha/2}$, $t > 0$, and arbitrary cutoff $u_0 > 0$: the Poisson-summed spatial kernel on $(0, u_0)$ and the classical theta trace on $[u_0, \infty)$ are $\mu_{\alpha/2}$-integrable, the global inverse power moment evaluates to the Weyl leading term
--
--   $$\int_{(0,\infty)} \operatorname{vol}(\mathbb{T}^d)\,(4\pi t^{2/\alpha} u)^{-d/2}\,d\mu_{\alpha/2}(u) = \operatorname{vol}(\mathbb{T}^d)\,\frac{2\,\Gamma(d/\alpha)}{(4\pi)^{d/2}\,\alpha\,\Gamma(d/2)}\,t^{-d/\alpha},$$
--
--   and the fractional heat trace satisfies the exact identity
--
--   $$\mathcal{Z}_{\Lambda,\alpha}(t) = \int_{(0, u_0)} \operatorname{vol}(\mathbb{T}^d)\,(4\pi t^{2/\alpha} u)^{-d/2}\left(1 + \sum_{n \in \Lambda \setminus \{0\}} e^{-\|n\|^2/(4 t^{2/\alpha} u)}\right) d\mu_{\alpha/2}(u) + \int_{[u_0, \infty)} \Theta_{\Lambda^*}(t^{2/\alpha} u)\,d\mu_{\alpha/2}(u).$$
--
--   Splitting at $u_0$ isolates short-time spatial lattice geodesics on $(0, u_0)$ from high-frequency spectral modes on $[u_0, \infty)$.
--
--   **Formalization Note** Uses `Set.Ioo 0 u₀` and `Set.Ici u₀` to partition $(0, \infty)$ cleanly at $u_0 > 0$.
-- source:
--   Open Problem target (Part 2): Uniform Scale-Split Trace Formula on Flat Tori

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

theorem scale_split_dual_trace_identity
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ)
    (t : ℝ) (ht : 0 < t)
    (u₀ : ℝ) (hu₀ : 0 < u₀) :
    IntegrableOn (fun u : ℝ =>
      torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
        (1 + dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u))) (Set.Ioo 0 u₀) μ ∧
    IntegrableOn (fun u : ℝ =>
      classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u)) (Set.Ici u₀) μ ∧
    (∫ u in Set.Ioi 0,
      torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) ∂μ =
      weylLeadingTerm d Λ α t) ∧
    fractionalHeatTrace Λ α t =
      (∫ u in Set.Ioo 0 u₀,
        torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
          (1 + dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) ∂μ) +
      (∫ u in Set.Ici u₀,
        classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) ∂μ) := by sorry

end FractionalTorusHeatTrace
