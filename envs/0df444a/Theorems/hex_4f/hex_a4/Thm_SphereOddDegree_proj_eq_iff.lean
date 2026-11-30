-- Prove2me | Theorems.hex_4f.hex_a4.Thm_SphereOddDegree_proj_eq_iff
-- name    : SphereOddDegree.proj_eq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:10.037228+00:00
-- url     : https://prove2.me/theorems/4fa4645d-0b45-45a2-a46b-f1706dab23cc
-- title:
--   Sphere Odd Degree: proj eq iff
-- statement:
--   Two sphere points have the same image under `proj n` iff they are equal or
--   antipodal. This is the membership criterion for the fibers of the quotient
--   projection.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L361-L363
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L361-L363

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_eq_iff {n : ℕ} {x y : Sphere n} :
    proj n y = proj n x ↔ y = x ∨ y = -x := by sorry
