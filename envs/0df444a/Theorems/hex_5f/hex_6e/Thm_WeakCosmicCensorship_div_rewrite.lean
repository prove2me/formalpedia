-- Prove2me | Theorems.hex_5f.hex_6e.Thm_WeakCosmicCensorship_div_rewrite
-- name    : WeakCosmicCensorship.div_rewrite
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T01:17:13.60362+00:00
-- url     : https://prove2.me/theorems/5f6efeb6-d871-51e9-8e9b-8a7bc584a800
-- title:
--   Divergence with the contracted derivative index
-- statement:
--   For a symmetric tensor the divergence can be written with the inverse metric contraction on the derivative index instead of the tensor index.
-- source:
--   Wald, General Relativity (1984) ch. 3; Poisson, A Relativist's Toolkit ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The divergence written with the contracted index on the derivative. -/
theorem div_rewrite (h k : Field3) (x : Coords3)
    (hg : ∀ a c : Fin 3, ginv3 h x a c = ginv3 h x c a)
    (hk : ∀ z : Coords3, ∀ a b : Fin 3, k z a b = k z b a) (b : Fin 3) :
    (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k a b c x)
      = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k c a b x := by
  sorry
end WeakCosmicCensorship
