-- Prove2me | Theorems.hex_67.hex_29.Thm_WeakCosmicCensorship_riemannLower_pair_exchange
-- name    : WeakCosmicCensorship.riemannLower_pair_exchange
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T01:17:14.358135+00:00
-- url     : https://prove2.me/theorems/67294b8a-6578-5109-92c7-66a36e320172
-- title:
--   Pair exchange for the lowered Riemann tensor
-- statement:
--   The lowered Riemann tensor is symmetric under the exchange of its first pair of indices with its second.
-- source:
--   Wald, General Relativity (1984) ch. 3; Poisson, A Relativist's Toolkit ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The lowered Riemann tensor is symmetric in its two pairs of indices. -/
theorem riemannLower_pair_exchange (g : MetricField)
    (hΓ : ∀ y : Coords, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (hA1 : ∀ a b c d : Fin 4, ∀ x : Coords,
      riemannLower g a b c d x = - riemannLower g b a c d x)
    (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x = riemannLower g c d a b x := by
  sorry
end WeakCosmicCensorship
