-- Prove2me | Theorems.hex_a8.hex_c4.Thm_Nikodym_MultiQuad_natCast_mem_radSpan
-- name    : Nikodym.MultiQuad.natCast_mem_radSpan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:56:15.631334+00:00
-- url     : https://prove2.me/theorems/a8c45ab8-f3b6-4fb6-a24c-d8dc2df3d0f8
-- title:
--   Multi Quad: nat Cast mem rad Span
-- statement:
--   Blueprint K01 (auxiliary).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L94-L96
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L94-L96

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad

theorem Nikodym.MultiQuad.natCast_mem_radSpan (s : Finset ℕ) (n : ℕ) : (n : ℝ) ∈ radSpan s := by sorry
