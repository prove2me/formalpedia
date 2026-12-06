-- Prove2me | Theorems.hex_97.hex_d9.Thm_WeakCosmicCensorship_riemannLower_antisymm_first_symm
-- name    : WeakCosmicCensorship.riemannLower_antisymm_first_symm
-- status  : Open
-- author  : @BishopWolf
-- created : 2026-12-06T01:38:39.660833+00:00
-- url     : https://prove2.me/theorems/97d9979e-b409-508b-86c0-7ffaa0bb2388
-- title:
--   Antisymmetry of the lowered Riemann tensor in its first pair
-- statement:
--   For a spacetime metric that is symmetric as a function of the point, the fully lowered Riemann tensor is antisymmetric in its first pair of indices: $R_{abcd} + R_{bacd} = 0$. The symmetry of the metric as a function, and not merely at the point, is what makes the chart Christoffel symbols symmetric in their lower indices, and the identity follows from that torsion-free structure.
-- source:
--   Physlib gravitation branch, weak cosmic censorship development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The lowered Riemann tensor is antisymmetric in its first pair, for a metric that is symmetric
as a function of the point. -/
theorem riemannLower_antisymm_first_symm (g : MetricField) (x : Coords)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a)
    (hinv : IsUnit (g x).det) (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g b a c d x = 0 :=
  sorry
end WeakCosmicCensorship
