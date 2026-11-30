-- Prove2me | Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
-- name    : SphereOddDegree.antipodalHomeomorph_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:13:54.163443+00:00
-- url     : https://prove2.me/theorems/a15189ca-dca8-4a09-a5ac-4d453b89e79d
-- title:
--   Sphere Odd Degree: antipodal Homeomorph apply
-- statement:
--   The Sphere Odd Degree construction uses the antipodal Homeomorph apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L72-L74
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L72-L74

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.antipodalHomeomorph_apply {n : ℕ} (x : Sphere n) :
    antipodalHomeomorph n x = -x := by sorry

attribute [defeq] SphereOddDegree.antipodalHomeomorph_apply
