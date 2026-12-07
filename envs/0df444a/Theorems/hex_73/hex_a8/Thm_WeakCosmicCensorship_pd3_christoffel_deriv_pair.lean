-- Prove2me | Theorems.hex_73.hex_a8.Thm_WeakCosmicCensorship_pd3_christoffel_deriv_pair
-- name    : WeakCosmicCensorship.pd3_christoffel_deriv_pair
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T11:15:08.992117+00:00
-- url     : https://prove2.me/theorems/73a8592a-e91c-53a8-bcc4-be9ef914128e
-- title:
--   The derivative half of the ambient Riemann tensor pulled back to the slice
-- statement:
--   Let $\iota$ be a chart map from the slice into the ambient chart and let $\Gamma^A{}_{BC}$ be the chart Christoffel symbols of a chart metric.  Then the difference of the derivatives of the ambient symbol along two slice directions, composed with the embedding, is the difference of the two ambient gradients contracted with the corresponding Jacobian columns:
--   $$\partial_c(\Gamma^A{}_{BD}\circ\iota) - \partial_d(\Gamma^A{}_{BC}\circ\iota) = \sum_F \partial_F\Gamma^A{}_{BD}(\iota(x))\,\partial_c\iota^F(x) - \sum_F \partial_F\Gamma^A{}_{BC}(\iota(x))\,\partial_d\iota^F(x).$$
--   This is the derivative term that appears when the ambient Riemann tensor is evaluated on two slice directions and a tangent frame vector: the frame vector's covariant derivative contains the ambient symbol composed with the embedding, and differentiating it produces exactly this pair.  The statement is the two chain-rule instances subtracted, with no symmetry of the metric used, so it holds for any chart metric.
-- source:
--   R. M. Wald, General Relativity (1984), Appendix B; chart calculus of the development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

theorem pd3_christoffel_deriv_pair (g : MetricField) (ι : Coords3 → Coords) (x : Coords3)
    (c d : Fin 3) (A B C D : Fin 4)
    (hι : DifferentiableAt ℝ ι x)
    (hΓC : DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (hΓD : DifferentiableAt ℝ (christoffel g A B D) (ι x)) :
    pd3 c (fun y => christoffel g A B D (ι y)) x
        - pd3 d (fun y => christoffel g A B C (ι y)) x
      = (∑ F : Fin 4, pd F (christoffel g A B D) (ι x) * jac34 ι x F c)
        - ∑ F : Fin 4, pd F (christoffel g A B C) (ι x) * jac34 ι x F d := by
  sorry

end WeakCosmicCensorship
