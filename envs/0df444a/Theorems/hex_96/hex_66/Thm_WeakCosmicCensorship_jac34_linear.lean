-- Prove2me | Theorems.hex_96.hex_66.Thm_WeakCosmicCensorship_jac34_linear
-- name    : WeakCosmicCensorship.jac34_linear
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T01:27:44.676885+00:00
-- url     : https://prove2.me/theorems/9666cc85-8431-5a94-ab9f-5d68a3992bb2
-- title:
--   Jacobian of an affine embedding
-- statement:
--   An affine map into spacetime has constant Jacobian, equal to its linear part applied to the corresponding coordinate direction.
-- source:
--   Physlib gravitation branch, weak cosmic censorship development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The Jacobian of an affine embedding is the linear part applied to the coordinate direction. -/
theorem jac34_linear (M : Coords3 →L[ℝ] Coords) (x : Coords3) (A : Fin 4) (a : Fin 3) :
    jac34 (⇑M) x A a = M (dir3 a) A := by
  sorry
end WeakCosmicCensorship
