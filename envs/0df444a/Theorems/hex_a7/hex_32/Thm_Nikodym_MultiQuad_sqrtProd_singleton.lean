-- Prove2me | Theorems.hex_a7.hex_32.Thm_Nikodym_MultiQuad_sqrtProd_singleton
-- name    : Nikodym.MultiQuad.sqrtProd_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:02.179728+00:00
-- url     : https://prove2.me/theorems/a732bb8f-3e4e-49e3-b30e-e3a94380a9bb
-- title:
--   Multi Quad: sqrt Prod singleton
-- statement:
--   Blueprint K01 (auxiliary).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L59-L59
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L59-L59

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad

theorem Nikodym.MultiQuad.sqrtProd_singleton (p : ℕ) : sqrtProd {p} = Real.sqrt p := by sorry
