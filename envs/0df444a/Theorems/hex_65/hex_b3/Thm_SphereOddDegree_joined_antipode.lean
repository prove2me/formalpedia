-- Prove2me | Theorems.hex_65.hex_b3.Thm_SphereOddDegree_joined_antipode
-- name    : SphereOddDegree.joined_antipode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:11:53.167554+00:00
-- url     : https://prove2.me/theorems/65b3d302-44f7-5bd7-84ed-77d7d3a6919a
-- title:
--   Sphere Odd Degree: joined antipode
-- statement:
--   For `n ≥ 1`, every point `e : S^n` is joined by a path to its antipode `-e`
--   (the unit sphere of `ℝ^{n+1}` is path-connected when `n ≥ 1`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyNontrivial.lean#L57-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyNontrivial.lean#L57-L65

import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
import Mathlib.Analysis.Normed.Module.Connected
import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.joined_antipode (n : ℕ) (hn : 1 ≤ n) (e : Sphere n) : Joined e (-e) := by sorry
