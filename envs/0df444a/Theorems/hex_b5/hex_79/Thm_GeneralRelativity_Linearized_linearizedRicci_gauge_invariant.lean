-- Prove2me | Theorems.hex_b5.hex_79.Thm_GeneralRelativity_Linearized_linearizedRicci_gauge_invariant
-- name    : GeneralRelativity.Linearized.linearizedRicci_gauge_invariant
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-05T22:18:44.755008+00:00
-- url     : https://prove2.me/theorems/b579c7d8-f25b-51e5-9a40-43b7e2122b7e
-- title:
--   Gauge invariance of the linearized Ricci tensor
-- statement:
--   For a metric perturbation $h_{\mu\nu}$ around Minkowski space and a $C^3$ vector field $\xi^\mu$, the pure gauge shift $\delta h_{\mu\nu} = \partial_\mu\xi_\nu + \partial_\nu\xi_\mu$ leaves the linearized Ricci tensor unchanged: $$R^{(1)}_{\mu\nu}[h + \delta h] = R^{(1)}_{\mu\nu}[h]$$ wherever $h$ is $C^2$ and $\xi$ is $C^3$. The Ricci tensor is the trace of the Riemann tensor, so this is the contracted form of the gauge invariance of linearized curvature.
-- source:
--   Wald, General Relativity (1984), §4.4; source tree gravitation/vendor/Gravitation/Relativity/General/Linearized

import Mathlib
import Definitions.hex_eb.hex_9b.Def_LinearizedPerturbation
open GeneralRelativity.Linearized

theorem GeneralRelativity.Linearized.linearizedRicci_gauge_invariant (P : MetricPerturbation)
    (ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ)
    (hP : P.IsC2At x) (hξ : ∀ a, ContDiffAt ℝ 3 (fun z => ξ z a) x) (i j : Fin 4) :
    linearizedRicci (gaugeTransform P ξ) x i j = linearizedRicci P x i j := by sorry
