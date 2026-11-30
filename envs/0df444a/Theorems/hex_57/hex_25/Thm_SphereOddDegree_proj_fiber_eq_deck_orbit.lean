-- Prove2me | Theorems.hex_57.hex_25.Thm_SphereOddDegree_proj_fiber_eq_deck_orbit
-- name    : SphereOddDegree.proj_fiber_eq_deck_orbit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:39.790133+00:00
-- url     : https://prove2.me/theorems/57251972-74b5-4c0f-ab10-6374a8816091
-- title:
--   Sphere Odd Degree: proj fiber eq deck orbit
-- statement:
--   The fiber of `proj n` over `proj n x` is exactly the orbit of `x` under the
--   two deck transformations (the identity and the antipodal map): the pair
--   `{id x, antipodal n x} = {x, -x}`. This is `proj_fiber` phrased through the deck
--   transformations, making explicit that each fiber is a single deck-group orbit.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L427-L430
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L427-L430

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_fiber_eq_deck_orbit {n : ℕ} (x : Sphere n) :
    proj n ⁻¹' {proj n x} =
      {ContinuousMap.id (Sphere n) x, antipodal n x} := by sorry
