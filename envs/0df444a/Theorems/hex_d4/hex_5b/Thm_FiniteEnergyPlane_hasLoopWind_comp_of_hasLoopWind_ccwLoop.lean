-- Prove2me | Theorems.hex_d4.hex_5b.Thm_FiniteEnergyPlane_hasLoopWind_comp_of_hasLoopWind_ccwLoop
-- name    : FiniteEnergyPlane.hasLoopWind_comp_of_hasLoopWind_ccwLoop
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T16:52:22.897877+00:00
-- url     : https://prove2.me/theorems/d45bc236-94ac-5e79-b507-d0944c675d6e
-- title:
--   Winding along a loop around a point equals winding along a small circle
-- statement:
--   Let $U\subseteq\mathbb{C}$ be convex, $z_0\in\mathbb{C}$, $\tau>0$ with $\{|z-z_0|=\tau\}\subseteq U$, and let $G:\mathbb{C}\to\mathbb{C}$ be continuous and nonvanishing on $U\setminus\{z_0\}$. If $t\mapsto G(z_0+\tau e^{2\pi it})$ has winding number $k$, then for every $1$-periodic loop $c:\mathbb{R}\to U$ such that $t\mapsto c(t)-z_0$ has winding number $1$, the loop $t\mapsto G(c(t))$ has winding number $k$.
--
--   Role: the local index of an isolated zero, measured on one small circle, determines the winding of the map along any loop in a convex region that encircles the zero once; this transfers local computations at a zero to arbitrary boundary loops.
--
--   **Formalization Note** Winding numbers are `FiniteEnergyPlane.HasLoopWind` (continuous, $1$-periodic, nonvanishing loop with a continuous angle of total increase $2\pi k$); the circle is `z₀ + ccwLoop τ t`; convexity is `Convex ℝ U`.
-- source:
--   Standard homotopy invariance of the winding number; cf. W. Fulton, Algebraic Topology: A First Course, Springer GTM 153, 1995, Part II

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric

/-- Let `U ⊆ ℂ` be convex and let `G : ℂ → ℂ` be continuous and nonvanishing on `U \ {z₀}`. If the
circle of radius `τ > 0` about `z₀` lies in `U` and `G` has winding number `k` along it, then `G` has
winding number `k` along every loop `c` in `U` that winds once around `z₀`. -/
theorem hasLoopWind_comp_of_hasLoopWind_ccwLoop (G : ℂ → ℂ) (U : Set ℂ) (hU : Convex ℝ U)
    (z₀ : ℂ) (τ : ℝ) (hτ : 0 < τ) (hτU : sphere z₀ τ ⊆ U)
    (hG : ContinuousOn G (U \ {z₀})) (hG0 : ∀ z ∈ U, z ≠ z₀ → G z ≠ 0) {k : ℤ}
    (hk : HasLoopWind (fun t => G (z₀ + ccwLoop τ t)) k) (c : ℝ → ℂ) (hc : ∀ t, c t ∈ U)
    (hw : HasLoopWind (fun t => c t - z₀) 1) :
    HasLoopWind (fun t => G (c t)) k := by
  sorry

end FiniteEnergyPlane
