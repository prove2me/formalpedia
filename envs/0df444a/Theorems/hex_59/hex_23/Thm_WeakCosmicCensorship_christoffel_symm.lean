-- Prove2me | Theorems.hex_59.hex_23.Thm_WeakCosmicCensorship_christoffel_symm
-- name    : WeakCosmicCensorship.christoffel_symm
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T09:18:51.512851+00:00
-- url     : https://prove2.me/theorems/59239169-e5b3-5675-b48d-f5e679516d50
-- title:
--   The four-dimensional Christoffel symbol is symmetric in its lower indices
-- statement:
--   If the metric is symmetric as a function of the point, then the chart Christoffel symbol is symmetric in its two lower indices, $\Gamma^k{}_{ij} = \Gamma^k{}_{ji}$, at every point. The symmetry is assumed of the field and not of its value at one point, because the identity compares the derivatives $\partial_i g_{dj}$ and $\partial_j g_{id}$ of the metric. Torsion-freedom of the chart connection is the first input of the algebraic Bianchi identity.
-- source:
--   R. M. Wald, General Relativity (1984), Appendix B; chart calculus of the development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The four-dimensional Christoffel symbol is symmetric in its lower two indices whenever the
metric is symmetric as a function of the point. -/
theorem christoffel_symm (g : MetricField) (x : Coords)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (k i j : Fin 4) :
    christoffel g k i j x = christoffel g k j i x := by
  sorry

end WeakCosmicCensorship
