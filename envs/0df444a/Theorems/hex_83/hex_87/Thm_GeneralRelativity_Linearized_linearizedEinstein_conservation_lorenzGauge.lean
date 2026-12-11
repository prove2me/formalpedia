-- Prove2me | Theorems.hex_83.hex_87.Thm_GeneralRelativity_Linearized_linearizedEinstein_conservation_lorenzGauge
-- name    : GeneralRelativity.Linearized.linearizedEinstein_conservation_lorenzGauge
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-10T15:16:28.882486+00:00
-- url     : https://prove2.me/theorems/83876500-75e2-51f6-846d-fd4561eb4aec
-- title:
--   Conservation of the linearized Einstein tensor in Lorenz gauge
-- statement:
--   If the Lorenz condition $\partial^\mu \bar h_{\mu\nu} = 0$ holds on a neighbourhood of $x$, then the linearized Einstein tensor is conserved at $x$:
--   $$\partial^\mu G^{(1)}{}_{\mu\nu} = 0 \qquad \text{whenever } \partial^\mu\bar h_{\mu\nu} = 0 \text{ near } x .$$
--   In Lorenz gauge the field equation reduces to the wave equation $G^{(1)}{}_{\mu\nu} = -\tfrac12\Box_\eta\bar h_{\mu\nu}$, so its divergence is $-\tfrac12\Box_\eta(\partial^\mu\bar h_{\mu\nu})$, which vanishes because the gauge condition does. This is the special case of the conservation law that follows from the published Lorenz-gauge reduction, and it is a useful check for any general proof: the general identity must reproduce it without assuming a gauge.
-- source:
--   Wald, General Relativity (1984), §4.4 — linearized theory

import Mathlib
import Definitions.hex_eb.hex_9b.Def_LinearizedPerturbation
open GeneralRelativity.Linearized GeneralRelativity.Metrics

theorem GeneralRelativity.Linearized.linearizedEinstein_conservation_lorenzGauge (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x)
    (hgauge : ∀ᶠ y in nhds x, ∀ j, IsLorenzGauge P y j) (ν : Fin 4) :
    ∑ μ : Fin 4, minkowskiMetric4 μ μ *
      CoordinateCurvature.coordDeriv μ (fun y => linearizedEinstein P y μ ν) x = 0 := by sorry
