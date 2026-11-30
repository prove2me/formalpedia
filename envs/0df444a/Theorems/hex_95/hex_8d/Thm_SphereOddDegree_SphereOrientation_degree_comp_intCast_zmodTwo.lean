-- Prove2me | Theorems.hex_95.hex_8d.Thm_SphereOddDegree_SphereOrientation_degree_comp_intCast_zmodTwo
-- name    : SphereOddDegree.SphereOrientation.degree_comp_intCast_zmodTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:49:15.03364+00:00
-- url     : https://prove2.me/theorems/958d6293-4654-50d0-8679-22115322094b
-- title:
--   Sphere Orientation: degree comp int Cast zmod Two
-- statement:
--   Multiplicativity of the mod-2 degree on the bundled orientation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L184-L187
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L184-L187

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degree_comp_intCast_zmodTwo {n : ℕ} (f g : C(Sphere n, Sphere n)) :
    ((o.degree (g.comp f) : ZMod 2))
      = (o.degree g : ZMod 2) * (o.degree f : ZMod 2) := by sorry
