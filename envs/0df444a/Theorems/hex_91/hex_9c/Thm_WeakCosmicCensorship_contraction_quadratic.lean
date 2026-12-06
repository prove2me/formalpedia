-- Prove2me | Theorems.hex_91.hex_9c.Thm_WeakCosmicCensorship_contraction_quadratic
-- name    : WeakCosmicCensorship.contraction_quadratic
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T01:17:09.296494+00:00
-- url     : https://prove2.me/theorems/919c7818-783e-5b33-8f73-111cc2225914
-- title:
--   Quadratic contraction identity
-- statement:
--   Contracting two copies of a symmetric spatial tensor against the inverse metric twice gives the squared trace minus the squared norm.
-- source:
--   Wald, General Relativity (1984) ch. 3; Poisson, A Relativist's Toolkit ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The quadratic contraction of two symmetric spatial tensors. -/
theorem contraction_quadratic (h k : Field3) (x : Coords3)
    (hg : ∀ a b : Fin 3, ginv3 h x a b = ginv3 h x b a)
    (hk : ∀ a b : Fin 3, k x a b = k x b a) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      ginv3 h x a c * ginv3 h x b d * (k x a c * k x b d - k x a d * k x b c))
      = (tr3 h k x) ^ 2 - kNormSq3 h k x := by
  sorry
end WeakCosmicCensorship
