-- Prove2me | Theorems.hex_b8.hex_d8.Thm_SphereOddDegree_ne_neg_self
-- name    : SphereOddDegree.ne_neg_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:32.273353+00:00
-- url     : https://prove2.me/theorems/b8d8bc7e-f30b-56b7-a1bc-16fcefcfafcb
-- title:
--   Sphere Odd Degree: ne neg self
-- statement:
--   The antipodal map is fixed-point free on the sphere, reversed orientation:
--   `x ≠ -x`. This is the `.symm` of the canonical `antipodal_ne_self`; it is the
--   orientation consumed by `Set.ncard_pair`/`Set.encard_pair` on the fibers of the
--   double cover.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L45-L46
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L45-L46

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.ne_neg_self {n : ℕ} (x : Sphere n) : x ≠ -x := by sorry
