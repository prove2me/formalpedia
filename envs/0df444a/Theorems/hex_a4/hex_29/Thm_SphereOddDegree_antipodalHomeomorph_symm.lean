-- Prove2me | Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
-- name    : SphereOddDegree.antipodalHomeomorph_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:14:44.932232+00:00
-- url     : https://prove2.me/theorems/a429b958-ce59-4701-b187-f178283d841f
-- title:
--   Sphere Odd Degree: antipodal Homeomorph symm
-- statement:
--   The Sphere Odd Degree construction uses the antipodal Homeomorph symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L77-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L77-L79

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.antipodalHomeomorph_symm (n : ℕ) :
    (antipodalHomeomorph n).symm = antipodalHomeomorph n := by sorry

attribute [defeq] SphereOddDegree.antipodalHomeomorph_symm
