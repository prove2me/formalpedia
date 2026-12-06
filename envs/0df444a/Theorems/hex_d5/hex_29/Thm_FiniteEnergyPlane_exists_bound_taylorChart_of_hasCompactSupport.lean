-- Prove2me | Theorems.hex_d5.hex_29.Thm_FiniteEnergyPlane_exists_bound_taylorChart_of_hasCompactSupport
-- name    : FiniteEnergyPlane.exists_bound_taylorChart_of_hasCompactSupport
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T17:47:56.163781+00:00
-- url     : https://prove2.me/theorems/d529d1d1-b428-5c34-a6f1-850522d0631a
-- title:
--   Pointwise C^0 and C^1 bounds for maps u0 + xi + F(u0 + xi) - F(u0) - DF(u0) xi on the closed disk
-- statement:
--   Let $E$ be a finite-dimensional real normed space, $F:E\to E$ a smooth map with compact support, and $u_0:\mathbb{C}\to E$ smooth on the closed unit disk $\bar D$. For $\xi:\mathbb{C}\to E$ put
--   $$u_\xi(z)=u_0(z)+\xi(z)+\big(F(u_0(z)+\xi(z))-F(u_0(z))-DF(u_0(z))\,\xi(z)\big).$$
--
--   Then there is $K\ge0$ such that for every $\xi$ smooth on $\bar D$, the map $u_\xi$ is smooth on $\bar D$ and, for every $z\in\bar D$,
--   $$|u_\xi(z)-u_0(z)|\le K\,|\xi(z)|,\qquad \|Du_\xi(z)-Du_0(z)\|\le K\big(|\xi(z)|+\|D\xi(z)\|\big),$$
--   where $D$ denotes the derivative within $\bar D$.
--
--   Role: uniform pointwise $C^0$/$C^1$ control of maps parametrized by vector fields $\xi$ along $u_0$ through the chart $(z,v)\mapsto u_0(z)+v+F(u_0(z)+v)-F(u_0(z))-DF(u_0(z))v$, whose derivative in $v$ at $v=0$ is the identity; used for the charts of `FiniteEnergyPlane.exists_boundary_chart_of_isEmbeddedHoloDisk`.
--
--   **Formalization Note** Smoothness on $\bar D$ is `ContDiffOn ℝ ∞` on `closedBall 0 1`; $DF$ is `fderiv ℝ F`, and $Du_\xi(z)$, $Du_0(z)$, $D\xi(z)$ are `fderivWithin ℝ · (closedBall 0 1) z`; norms of derivatives are operator norms.
-- source:
--   Standard; cf. H. Hofer, Invent. Math. 114 (1993), § 3 and U. Hryniewicz, J. Symplectic Geom. 12 (2014), Lemma 3.5 (charts around a holomorphic disk)

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Pointwise `C⁰` and `C¹` bounds for maps of the form `u₀ + ξ + F(u₀ + ξ) - F(u₀) - DF(u₀) ξ`.
Let `E` be a finite-dimensional real normed space, `F : E → E` smooth with compact support, and
`u₀ : ℂ → E` smooth on the closed unit disk `D̄`. There is `K ≥ 0` such that for every `ξ : ℂ → E`
smooth on `D̄`, the map `u(z) = u₀ z + ξ z + (F (u₀ z + ξ z) - F (u₀ z) - DF(u₀ z) (ξ z))` is smooth on
`D̄` and, for every `z ∈ D̄`, `‖u z - u₀ z‖ ≤ K ‖ξ z‖` and
`‖Du(z) - Du₀(z)‖ ≤ K (‖ξ z‖ + ‖Dξ(z)‖)`, derivatives being taken within `D̄`. -/
theorem exists_bound_taylorChart_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E → E) (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (u₀ : ℂ → E) (hu₀ : ContDiffOn ℝ ∞ u₀ (closedBall 0 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      ContDiffOn ℝ ∞ (fun z => u₀ z + ξ z + (F (u₀ z + ξ z) - F (u₀ z) -
        fderiv ℝ F (u₀ z) (ξ z))) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        ‖u₀ z + ξ z + (F (u₀ z + ξ z) - F (u₀ z) - fderiv ℝ F (u₀ z) (ξ z)) - u₀ z‖ ≤
          K * ‖ξ z‖ ∧
        ‖fderivWithin ℝ (fun w => u₀ w + ξ w + (F (u₀ w + ξ w) - F (u₀ w) -
            fderiv ℝ F (u₀ w) (ξ w))) (closedBall 0 1) z -
          fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤
          K * (‖ξ z‖ + ‖fderivWithin ℝ ξ (closedBall 0 1) z‖) := by
  sorry

end FiniteEnergyPlane
