-- Prove2me | Theorems.hex_73.hex_fe.Thm_SphereOddDegree_isOddMap_iff_comp_antipodal
-- name    : SphereOddDegree.isOddMap_iff_comp_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:02:43.803911+00:00
-- url     : https://prove2.me/theorems/73fef2d6-6912-4a2b-a7cd-e1ec91a74bae
-- title:
--   Sphere Odd Degree: is Odd Map iff comp antipodal
-- statement:
--   Oddness is equivalent to commuting with the bundled antipodal map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L134-L145
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L134-L145

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.isOddMap_iff_comp_antipodal
  {n : ℕ}
  {f : C(Sphere n, Sphere n)} :
    IsOddMap f ↔ f.comp (antipodal n) = (antipodal n).comp f := by sorry
