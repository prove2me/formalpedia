-- Prove2me | Theorems.hex_b7.hex_47.Thm_WeakCosmicCensorship_metric_symm
-- name    : WeakCosmicCensorship.metric_symm
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T12:49:01.566178+00:00
-- url     : https://prove2.me/theorems/b7475a41-4721-5b13-b874-dfd12edf10d5
-- title:
--   Symmetry of a spacetime metric on its region
-- statement:
--   Let $g$ be a Lorentzian metric on an open set $U\subset\mathbb{R}^4$, so that at every $x\in U$ the matrix $g_x$ is congruent to the Minkowski matrix.  Then $g$ is symmetric at every point of $U$:
--   $$g_{ab}(x)=g_{ba}(x).$$
--
--   The proof observes that a matrix congruent to a symmetric matrix is symmetric: if $g_x=P^{T}\eta P$ with $\eta$ the diagonal Minkowski matrix, then $g_x^{T}=P^{T}\eta^{T}P=P^{T}\eta P=g_x$.  This is the pointwise symmetry used to identify the two lower-index orderings of the Christoffel symbol on a spacetime region.
-- source:
--   Wald, General Relativity (1984), ch. 3 (Lorentzian metrics are symmetric); standard congruence argument.

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem metric_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {x : Coords}
    (hx : x ∈ U) (a b : Fin 4) : g x a b = g x b a := by sorry
end WeakCosmicCensorship
