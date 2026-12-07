-- Prove2me | Theorems.hex_7b.hex_b4.Thm_WeakCosmicCensorship_pd3_metric_eq_christoffel
-- name    : WeakCosmicCensorship.pd3_metric_eq_christoffel
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T12:15:00.259485+00:00
-- url     : https://prove2.me/theorems/7bb4c34e-b284-538c-b8ef-563ea8df7a33
-- title:
--   Metric compatibility along an embedded slice
-- statement:
--   Let $g$ be a Lorentzian metric on an open set $U$, and let $\iota:\mathbb{R}^3\to U$ be a differentiable embedding whose image is a slice.  Write $\Gamma^A{}_{BC}$ for the Christoffel symbols of $g$ and $J^A{}_a=\partial_a\iota^A$ for the Jacobian of the embedding.
--
--   **Conclusion:** for every point $x$ of the slice and all indices $a,b\in\{0,1,2,3\}$, $c\in\{0,1,2\}$,
--   $$\partial_cigl(g_{AB}(\iota(x))\bigr)
--     =\sum_E\Bigl(\sum_F \Gamma^F{}_{EA}(\iota(x))\,g_{FB}(\iota(x))
--       +\sum_F \Gamma^F{}_{EB}(\iota(x))\,g_{AF}(\iota(x))\Bigr)J^E{}_c(x).$$
--
--   This is metric compatibility $\nabla g=0$ pulled back along the slice: the derivative of an ambient metric component along a slice direction is the ambient Christoffel symbol contracted with the metric and the Jacobian.  It is the base identity used when the Gauss and Codazzi equations differentiate the induced metric.
-- source:
--   Wald, General Relativity (1984), ch. 3 (metric compatibility); Poisson, A Relativist’s Toolkit, ch. 3.

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem pd3_metric_eq_christoffel {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x)
    (a b : Fin 4) (c : Fin 3) :
    pd3 c (fun y => g (ι y) a b) x
      = ∑ E : Fin 4, (∑ F : Fin 4, christoffel g F E a (ι x) * g (ι x) F b
          + ∑ F : Fin 4, christoffel g F E b (ι x) * g (ι x) a F) * jac34 ι x E c := by sorry
end WeakCosmicCensorship
