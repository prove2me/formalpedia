-- Prove2me | Theorems.hex_58.hex_b9.Thm_SphereOddDegree_proj_comp_antipodal
-- name    : SphereOddDegree.proj_comp_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:23.073694+00:00
-- url     : https://prove2.me/theorems/58b97be7-6d97-5048-a975-faf2023600bb
-- title:
--   Sphere Odd Degree: proj comp antipodal
-- statement:
--   Bundled form of `proj_antipodal`: precomposing `proj n` with the antipodal
--   map recovers `proj n`. This is the deck-transformation identity
--   `proj n ∘ antipodal n = proj n` for the nontrivial deck transformation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L121-L124
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L121-L124

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_comp_antipodal (n : ℕ) :
    (proj n).comp (antipodal n) = proj n := by sorry
