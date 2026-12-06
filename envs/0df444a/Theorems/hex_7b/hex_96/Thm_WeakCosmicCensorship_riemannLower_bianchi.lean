-- Prove2me | Theorems.hex_7b.hex_96.Thm_WeakCosmicCensorship_riemannLower_bianchi
-- name    : WeakCosmicCensorship.riemannLower_bianchi
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T01:17:09.88019+00:00
-- url     : https://prove2.me/theorems/7b96a1a3-7ca7-5715-a177-ecb9de06527b
-- title:
--   Bianchi identity for the lowered Riemann tensor
-- statement:
--   When the Christoffel symbol is symmetric in its lower indices the lowered Riemann tensor satisfies the algebraic Bianchi identity.
-- source:
--   Wald, General Relativity (1984) ch. 3; Poisson, A Relativist's Toolkit ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The algebraic Bianchi identity for the lowered Riemann tensor, from the symmetry of the
Christoffel symbol. -/
theorem riemannLower_bianchi (g : MetricField)
    (hΓ : ∀ y : Coords, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x + riemannLower g a c d b x + riemannLower g a d b c x = 0 := by
  sorry
end WeakCosmicCensorship
