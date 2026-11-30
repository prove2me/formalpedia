-- Prove2me | Theorems.hex_bb.hex_54.Thm_SphereOddDegree_proj_surjective
-- name    : SphereOddDegree.proj_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:36:24.420643+00:00
-- url     : https://prove2.me/theorems/bb543854-88b2-5573-a93f-51d3af166893
-- title:
--   Sphere Odd Degree: proj surjective
-- statement:
--   The quotient projection is surjective.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L176-L178
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L176-L178

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_surjective (n : ℕ) :
    Function.Surjective (proj n) := by sorry
