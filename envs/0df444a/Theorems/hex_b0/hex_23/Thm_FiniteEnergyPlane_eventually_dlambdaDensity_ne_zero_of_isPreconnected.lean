-- Prove2me | Theorems.hex_b0.hex_23.Thm_FiniteEnergyPlane_eventually_dlambdaDensity_ne_zero_of_isPreconnected
-- name    : FiniteEnergyPlane.eventually_dlambdaDensity_ne_zero_of_isPreconnected
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-13T21:11:01.594046+00:00
-- url     : https://prove2.me/theorems/b023acd2-4ae8-5fa0-8def-df986b437869
-- title:
--   Zeros of the dλ-density of a pseudoholomorphic curve with positive dλ-energy are isolated
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact form $\lambda$, let $J$ be a $d\lambda$-compatible complex structure on $\xi$, and let $\tilde J$ be the associated $\mathbb{R}$-invariant almost complex structure on $\mathbb{R}^4\setminus\{0\}\cong\mathbb{R}\times S$. Let $U\subset\mathbb{C}$ be open and connected and let $u:U\to\mathbb{R}^4\setminus\{0\}$ be a smooth $\tilde J$-holomorphic map with
--   $$\int_U u^*d\lambda>0 .$$
--   Then the zeros of the density of $u^*d\lambda$ (with respect to $ds\wedge dt$) are isolated in $U$: every $z\in U$ has a punctured neighbourhood on which this density does not vanish.
--
--   Role: a general structural fact about the $\xi$-component of pseudoholomorphic curves in the symplectization, used to find points where the projection to $S$ is an immersion.
--
--   **Formalization Note** The hypotheses are `IsOpen U`, `IsPreconnected U`, `ContDiffOn ℝ ∞ u U`, `u z ≠ 0` on $U$, `JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u` and `0 < dlambdaEnergy H U u`; the conclusion is `∀ᶠ w in 𝓝[≠] z, dlambdaDensity H u w ≠ 0` for every `z ∈ U`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Theorem 1.14 and Section 10

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Zeros of the `dλ`-density of a `J̃`-holomorphic curve on a connected open set with positive
`dλ`-energy are isolated. -/
theorem eventually_dlambdaDensity_ne_zero_of_isPreconnected (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u U) (hu0 : ∀ z ∈ U, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u)
    (hpos : 0 < dlambdaEnergy H U u) (z : ℂ) (hz : z ∈ U) :
    ∀ᶠ w in 𝓝[≠] z, dlambdaDensity H u w ≠ 0 := by
  sorry

end FiniteEnergyPlane
