-- Prove2me | Theorems.hex_b5.hex_1a.Thm_interp_right_mem_I
-- name    : interp_right_mem_I
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:21:42.11872+00:00
-- url     : https://prove2.me/theorems/b51a3f0a-ea30-528b-8978-4b46435165d9
-- title:
--   interp right mem I: interp right mem I
-- statement:
--   The interp right mem I construction uses the interp right mem I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/interpolate.lean#L32-L34
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/interpolate.lean#L32-L34

import Definitions.hex_4d.hex_06.Def_Lean4_dipath
import Definitions.hex_81.hex_fb.Def_Lean4_dTop
import Definitions.hex_87.hex_84.Def_Lean4_interpolate
set_option autoImplicit true
open scoped unitInterval
universe u

theorem interp_right_mem_I (T b : I) : (σ T : ℝ) + ↑T * ↑b ∈ I := by sorry
