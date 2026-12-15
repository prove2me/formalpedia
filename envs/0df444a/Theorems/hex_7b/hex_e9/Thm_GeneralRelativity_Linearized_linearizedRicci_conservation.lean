-- Prove2me | Theorems.hex_7b.hex_e9.Thm_GeneralRelativity_Linearized_linearizedRicci_conservation
-- name    : GeneralRelativity.Linearized.linearizedRicci_conservation
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-10T13:45:10.155536+00:00
-- url     : https://prove2.me/theorems/7be93387-380f-5dab-a5cd-6ea8eb3352ca
-- title:
--   Contracted Bianchi identity of the linearized Ricci tensor
-- statement:
--   The divergence of the linearized Ricci tensor is half the gradient of the linearized scalar curvature:
--   $$\partial^\mu R^{(1)}{}_{\mu\nu} = \tfrac12\,\partial_\nu R^{(1)},$$
--   for every perturbation that is $C^3$ at the point $x$. This is the contracted Bianchi identity in its first-order form, and it is where the content of conservation lives: the linearized Einstein tensor $G^{(1)}{}_{\mu\nu} = R^{(1)}{}_{\mu\nu} - \tfrac12\eta_{\mu\nu}R^{(1)}$ is divergence-free precisely because its two terms have the divergences $1/2$ and $1/2$ of the scalar gradient. Neither term vanishes on its own, so the identity is not a consequence of a gauge choice.
-- source:
--   Wald, General Relativity (1984), §4.4 — linearized theory

import Mathlib
import Definitions.hex_eb.hex_9b.Def_LinearizedPerturbation
open GeneralRelativity.Linearized GeneralRelativity.Metrics

theorem GeneralRelativity.Linearized.linearizedRicci_conservation (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x) (ν : Fin 4) :
    ∑ μ : Fin 4, minkowskiMetric4 μ μ *
      CoordinateCurvature.coordDeriv μ (fun y => linearizedRicci P y μ ν) x
      = (1 / 2) * CoordinateCurvature.coordDeriv ν (fun y => linearizedRicciScalar P y) x := by sorry
