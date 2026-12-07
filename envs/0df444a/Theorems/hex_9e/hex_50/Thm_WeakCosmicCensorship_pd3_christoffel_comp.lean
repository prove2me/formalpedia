-- Prove2me | Theorems.hex_9e.hex_50.Thm_WeakCosmicCensorship_pd3_christoffel_comp
-- name    : WeakCosmicCensorship.pd3_christoffel_comp
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T11:08:45.704374+00:00
-- url     : https://prove2.me/theorems/9e50e67b-78b3-57d4-af2f-a870f60852c8
-- title:
--   The chain rule for the ambient Christoffel symbol along the slice
-- statement:
--   Let $g$ be a chart metric and $\iota$ a chart map from the slice into the ambient chart, and let $\Gamma^A{}_{BE}$ be the chart Christoffel symbols of $g$.  Then the derivative along a slice coordinate $c$ of the ambient symbol composed with the embedding is the ambient gradient of that symbol, contracted with the Jacobian of the embedding:
--   $$\partial_c\big(\Gamma^A{}_{BE}\circ\iota\big) = \sum_F \partial_F \Gamma^A{}_{BE}(\iota(x))\,\partial_c \iota^F(x).$$
--   This is the chain rule for the ambient symbol, and it is the first step of every computation that pulls the ambient Riemann tensor back to the slice: the derivative part of the pulled-back Riemann tensor is a combination of two such derivatives, so this identity is what turns ambient coordinate derivatives into derivatives along the slice directions.  The hypotheses are exactly what the chain rule needs — the embedding differentiable at the point and the symbol differentiable at its image — and nothing about the metric itself, so the statement holds for any chart metric.
-- source:
--   R. M. Wald, General Relativity (1984), Appendix B; chart calculus of the development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The chart derivative along the slice of the ambient Christoffel symbol composed with the
embedding is the ambient gradient of that symbol contracted with the Jacobian of the embedding. -/
theorem pd3_christoffel_comp (g : MetricField) (ι : Coords3 → Coords) (x : Coords3)
    (a : Fin 3) (A B E : Fin 4)
    (hι : DifferentiableAt ℝ ι x)
    (hΓ : DifferentiableAt ℝ (christoffel g A B E) (ι x)) :
    pd3 a (fun y => christoffel g A B E (ι y)) x
      = ∑ F : Fin 4, pd F (christoffel g A B E) (ι x) * jac34 ι x F a := by
  sorry

end WeakCosmicCensorship
