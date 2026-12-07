-- Prove2me | Theorems.hex_a0.hex_41.Thm_WeakCosmicCensorship_christoffel_symm_slice
-- name    : WeakCosmicCensorship.christoffel_symm_slice
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T12:28:08.268364+00:00
-- url     : https://prove2.me/theorems/a0415d5f-8eb7-5332-9783-8b928599f8f7
-- title:
--   Christoffel symmetry on a spacetime region
-- statement:
--   Let $g$ be a Lorentzian metric on an open set $U$, with chart Christoffel symbols $\Gamma^A{}_{BC}$.  If the metric is symmetric on $U$, then at every point $x\in U$ the two lower indices of the Christoffel symbol may be exchanged:
--   $$\Gamma^A{}_{BC}(x)=\Gamma^A{}_{CB}(x).$$
--
--   This is the torsion-free property of the chart connection, stated on the open region where the metric is Lorentzian rather than globally.  It is the bridge between the region-local definition of a spacetime and the global symmetry hypothesis used by the four-dimensional metric-compatibility lemma.
-- source:
--   Wald, General Relativity (1984), ch. 3 (torsion-free connection); Poisson, A Relativist’s Toolkit, ch. 3.

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem christoffel_symm_slice {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    {x : Coords} (hx : x ∈ U) (a b c : Fin 4) :
    christoffel g a b c x = christoffel g a c b x := by sorry
end WeakCosmicCensorship
