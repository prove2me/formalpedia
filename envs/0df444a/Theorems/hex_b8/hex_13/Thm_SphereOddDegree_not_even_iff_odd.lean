-- Prove2me | Theorems.hex_b8.hex_13.Thm_SphereOddDegree_not_even_iff_odd
-- name    : SphereOddDegree.not_even_iff_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:35.919395+00:00
-- url     : https://prove2.me/theorems/b8137f94-ce93-5e70-a158-f9bb94204e90
-- title:
--   Sphere Odd Degree: not even iff odd
-- statement:
--   An integer fails to be even iff it is odd (project-local re-export of
--   `Int.not_even_iff_odd`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L98-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L98-L99

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.not_even_iff_odd (z : ℤ) : ¬ Even z ↔ Odd z := by sorry
