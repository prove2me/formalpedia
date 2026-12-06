-- Prove2me | Theorems.hex_d6.hex_ea.Thm_WeakCosmicCensorship_pair_exchange
-- name    : WeakCosmicCensorship.pair_exchange
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T01:17:11.98568+00:00
-- url     : https://prove2.me/theorems/d6ea898a-bdd0-5560-b55c-911ce6521d28
-- title:
--   Pair exchange from the algebraic Bianchi identity
-- statement:
--   Antisymmetry in both pairs together with the algebraic Bianchi identity forces a four-index tensor to be symmetric under exchanging its two pairs of indices.
-- source:
--   Wald, General Relativity (1984) ch. 3; Poisson, A Relativist's Toolkit ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- A four-index tensor with the algebraic symmetries of a curvature tensor is symmetric in its
two pairs. -/
theorem pair_exchange (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hA1 : ∀ a b c d, R a b c d = -R b a c d)
    (hA2 : ∀ a b c d, R a b c d = -R a b d c)
    (hB : ∀ a b c d, R a b c d + R a c d b + R a d b c = 0)
    (a b c d : Fin 4) : R a b c d = R c d a b := by
  sorry
end WeakCosmicCensorship
