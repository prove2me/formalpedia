-- Prove2me | Theorems.hex_58.hex_ef.Thm_Nikodym_MultiQuad_not_isSquare_of_squarefree
-- name    : Nikodym.MultiQuad.not_isSquare_of_squarefree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:30.848367+00:00
-- url     : https://prove2.me/theorems/58efd643-3439-51ec-9143-1c4793e311c0
-- title:
--   Multi Quad: not is Square of squarefree
-- statement:
--   Blueprint K01 (auxiliary): a squarefree natural number `> 1` is not a square.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L167-L173
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L167-L173

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad

theorem Nikodym.MultiQuad.not_isSquare_of_squarefree {r : ℕ} (hr1 : 1 < r) (hsq : Squarefree r) :
    ¬ IsSquare r := by sorry
