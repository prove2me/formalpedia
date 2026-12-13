-- Prove2me | Theorems.hex_7d.hex_19.Thm_FiniteEnergyPlane_tendsto_aCoord_atBot_of_isNondegenerateEnd
-- name    : FiniteEnergyPlane.tendsto_aCoord_atBot_of_isNondegenerateEnd
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-13T21:15:24.601664+00:00
-- url     : https://prove2.me/theorems/7d199066-a77b-5732-b101-99487dd5916a
-- title:
--   The symplectization coordinate tends to minus infinity at a negative nondegenerate puncture
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ with $\mathbb{R}^{2n+2}\setminus\{0\}\cong\mathbb{R}\times S$, and write $a$ for the $\mathbb{R}$-coordinate. Let $P=(x,T)$ be a periodic Reeb orbit and let $u$ be a map defined near a point $z_0\in\mathbb{C}$ which, in the cylindrical coordinates $(s,t)\mapsto z_0+e^{-2\pi(s+it)}$ at $z_0$, is a negative nondegenerate end asymptotic to $P$ (in the sense that $a(s,t)+Ts$ converges to a constant and the $S$-component converges exponentially to $x(-Tt+c)$, uniformly in $t$). Then
--   $$a(u(z))\to-\infty\qquad(z\to z_0,\ z\ne z_0).$$
--
--   Role: the basic behaviour of the $\mathbb{R}$-coordinate at a negative puncture, used to keep points of a punctured surface away from the punctures by bounds on $a$.
--
--   **Formalization Note** The hypothesis is `IsNondegenerateEnd H u (cylEndAt z₀) P (-1)`; the conclusion is `Tendsto (fun w => aCoord H (u w)) (𝓝[≠] z₀) atBot`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Theorem 1.14

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- At a negative nondegenerate end, the symplectization coordinate `aCoord ∘ u` tends to `-∞` at
the puncture. -/
theorem tendsto_aCoord_atBot_of_isNondegenerateEnd {n : ℕ} (H : V n → ℝ) (P : ReebOrbit H)
    (u : ℂ → V n) (z₀ : ℂ) (hnd : IsNondegenerateEnd H u (cylEndAt z₀) P (-1)) :
    Tendsto (fun w => aCoord H (u w)) (𝓝[≠] z₀) atBot := by
  sorry

end FiniteEnergyPlane
