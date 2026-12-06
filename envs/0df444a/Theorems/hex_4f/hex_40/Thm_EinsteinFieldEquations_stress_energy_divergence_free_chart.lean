-- Prove2me | Theorems.hex_4f.hex_40.Thm_EinsteinFieldEquations_stress_energy_divergence_free_chart
-- name    : EinsteinFieldEquations.stress_energy_divergence_free_chart
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-05T17:18:22.122079+00:00
-- url     : https://prove2.me/theorems/4f40697a-e0e3-5d46-afd4-a9e8c6eeb46d
-- title:
--   Divergence-free stress-energy from the chart-level field equations
-- statement:
--   Let a chart of a four-dimensional spacetime carry a symmetric metric with a prescribed inverse, giving Christoffel symbols, the Riemann and Ricci curvatures and the Einstein tensor. Let $T$ be a symmetric 2-tensor and suppose the Einstein field equations $G + \Lambda g = \kappa T$ hold on an open set $U$ with $\kappa \neq 0$. Then the covariant divergence of $T$ vanishes on $U$.

import Definitions.hex_7a.hex_1a.Def_efe_chart_curvature

import Definitions.hex_7a.hex_1a.Def_efe_chart_curvature

namespace EinsteinFieldEquations

theorem stress_energy_divergence_free_chart (g ginv T : (Fin 4 → ℝ) → Tensor2 4)
    (U : Set (Fin 4 → ℝ)) (Λ κ : ℝ) (hU : IsChartGeometry U g ginv) (hκ : κ ≠ 0)
    (hE : FieldEquations g ginv T Λ κ U) :
    StressEnergyDivergenceFree g ginv T U := by
  sorry

end EinsteinFieldEquations
