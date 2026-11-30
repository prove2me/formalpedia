-- Prove2me | Theorems.hex_a4.hex_02.Thm_SphereOddDegree_antipodal_isHomeomorph
-- name    : SphereOddDegree.antipodal_isHomeomorph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:51.527779+00:00
-- url     : https://prove2.me/theorems/a40254ba-e49d-4bdf-b672-2c6384b06abd
-- title:
--   Sphere Odd Degree: antipodal is Homeomorph
-- statement:
--   The antipodal map is a homeomorphism.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L97-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L97-L99

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.antipodal_isHomeomorph (n : ℕ) :
    IsHomeomorph (antipodal n : Sphere n → Sphere n) := by sorry
