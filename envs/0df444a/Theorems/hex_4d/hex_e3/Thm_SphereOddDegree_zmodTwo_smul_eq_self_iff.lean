-- Prove2me | Theorems.hex_4d.hex_e3.Thm_SphereOddDegree_zmodTwo_smul_eq_self_iff
-- name    : SphereOddDegree.zmodTwo_smul_eq_self_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:41.158526+00:00
-- url     : https://prove2.me/theorems/4de3b34b-0880-555f-bc10-ac6ddce32470
-- title:
--   Sphere Odd Degree: zmod Two smul eq self iff
-- statement:
--   **Scalar action over `ZMod 2`.** For a nonzero vector `x` in a `ZMod 2`
--   -module, `a • x = x` iff `a = 1`. (The only other scalar is `0`, which sends `x`
--   to `0 ≠ x`.)
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L111-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L111-L119

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.zmodTwo_smul_eq_self_iff {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {x : M} (hx : x ≠ 0) (a : ZMod 2) : a • x = x ↔ a = 1 := by sorry
