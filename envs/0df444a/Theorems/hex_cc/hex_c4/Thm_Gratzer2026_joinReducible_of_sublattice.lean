-- Prove2me | Theorems.hex_cc.hex_c4.Thm_Gratzer2026_joinReducible_of_sublattice
-- name    : Gratzer2026.joinReducible_of_sublattice
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:50:49.829201+00:00
-- url     : https://prove2.me/theorems/ccc4fd94-0a6c-522a-849e-513f48c998e1
-- title:
--   Join-reducible in $S$ implies join-reducible in $L$
-- statement:
--   An element of a sublattice $S$ that is join-reducible in $S$ is join-reducible in $L$.
-- source:
--   G. Grätzer, Which finite lattice extensions preserve congruence density?, arXiv:2612.07935v1 (2026), Section 1, nonnegativity of $\mathrm{dif}_j$

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

namespace Gratzer2026

theorem joinReducible_of_sublattice {α : Type*} [Lattice α] {S : Sublattice α} {x : S}
    (h : JoinReducible x) : JoinReducible (x : α) := by sorry

end Gratzer2026
