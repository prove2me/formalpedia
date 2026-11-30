-- Prove2me | Theorems.hex_8d.hex_93.Thm_SphereOddDegree_inducedOnRP_congr
-- name    : SphereOddDegree.inducedOnRP_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:06.523449+00:00
-- url     : https://prove2.me/theorems/8d933a55-6657-5b70-b3d9-ffd8b2382f4e
-- title:
--   Sphere Odd Degree: induced On RP congr
-- statement:
--   The descended map depends only on the underlying odd map, not on the chosen
--   oddness proof: equal odd maps descend to equal maps on `RP n`. (Proof
--   irrelevance handles the oddness hypotheses, so only the equality `f = g` of the
--   maps matters.)
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L314-L322
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L314-L322

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_congr
    {n : ℕ}
    {f g : C(Sphere n, Sphere n)}
    (hf : IsOddMap f)
    (hg : IsOddMap g)
    (h : f = g) :
    inducedOnRP f hf = inducedOnRP g hg := by sorry
