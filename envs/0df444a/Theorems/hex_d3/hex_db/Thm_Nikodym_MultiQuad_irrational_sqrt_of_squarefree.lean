-- Prove2me | Theorems.hex_d3.hex_db.Thm_Nikodym_MultiQuad_irrational_sqrt_of_squarefree
-- name    : Nikodym.MultiQuad.irrational_sqrt_of_squarefree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:55:50.385932+00:00
-- url     : https://prove2.me/theorems/d3db7c85-e97a-54d6-a47d-2a5eb5432a20
-- title:
--   Multi Quad: irrational sqrt of squarefree
-- statement:
--   Blueprint K01 (auxiliary): `√r` is irrational for squarefree `r > 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L176-L178
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L176-L178

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad

theorem Nikodym.MultiQuad.irrational_sqrt_of_squarefree {r : ℕ} (hr1 : 1 < r) (hsq : Squarefree r) :
    Irrational (Real.sqrt r) := by sorry
