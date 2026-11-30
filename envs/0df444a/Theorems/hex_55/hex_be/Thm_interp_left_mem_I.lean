-- Prove2me | Theorems.hex_55.hex_be.Thm_interp_left_mem_I
-- name    : interp_left_mem_I
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:21:21.22835+00:00
-- url     : https://prove2.me/theorems/55be78e9-b518-574d-af4e-68a7d23d01e6
-- title:
--   interp left mem I: interp left mem I
-- statement:
--   The interp left mem I construction uses the interp left mem I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/interpolate.lean#L28-L30
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/interpolate.lean#L28-L30

import Definitions.hex_4d.hex_06.Def_Lean4_dipath
import Definitions.hex_81.hex_fb.Def_Lean4_dTop
import Definitions.hex_87.hex_84.Def_Lean4_interpolate
set_option autoImplicit true
open scoped unitInterval
universe u

theorem interp_left_mem_I (T a : I) : (σ T : ℝ) * ↑a + ↑T ∈ I := by sorry
