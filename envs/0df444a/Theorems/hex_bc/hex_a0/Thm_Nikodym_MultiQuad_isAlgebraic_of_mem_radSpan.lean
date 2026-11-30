-- Prove2me | Theorems.hex_bc.hex_a0.Thm_Nikodym_MultiQuad_isAlgebraic_of_mem_radSpan
-- name    : Nikodym.MultiQuad.isAlgebraic_of_mem_radSpan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:59.783474+00:00
-- url     : https://prove2.me/theorems/bca015b0-71c3-44ca-9dec-6db04d4b1eef
-- title:
--   Multi Quad: is Algebraic of mem rad Span
-- statement:
--   Blueprint K01 (auxiliary): every element of `radSpan s` is algebraic over `ℚ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L123-L127
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L123-L127

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad

theorem Nikodym.MultiQuad.isAlgebraic_of_mem_radSpan {s : Finset ℕ} {x : ℝ} (hx : x ∈ radSpan s) :
    IsAlgebraic ℚ x := by sorry
