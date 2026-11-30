-- Prove2me | Theorems.hex_d5.hex_54.Thm_interpolate_left
-- name    : interpolate_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:21:48.440832+00:00
-- url     : https://prove2.me/theorems/d5546e66-ff50-5809-9659-4dd750c04cf9
-- title:
--   interpolate left: interpolate left
-- statement:
--   The interpolate left construction uses the interpolate left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/interpolate.lean#L57-L59
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/interpolate.lean#L57-L59

import Definitions.hex_4d.hex_06.Def_Lean4_dipath
import Definitions.hex_81.hex_fb.Def_Lean4_dTop
import Definitions.hex_87.hex_84.Def_Lean4_interpolate
set_option autoImplicit true
open scoped unitInterval
universe u
variable (f g : C(I, I))

theorem interpolate_left : (interpolate f g).curry 0 = f := by sorry
