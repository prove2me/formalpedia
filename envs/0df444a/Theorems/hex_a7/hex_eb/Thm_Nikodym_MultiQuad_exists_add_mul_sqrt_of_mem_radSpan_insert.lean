-- Prove2me | Theorems.hex_a7.hex_eb.Thm_Nikodym_MultiQuad_exists_add_mul_sqrt_of_mem_radSpan_insert
-- name    : Nikodym.MultiQuad.exists_add_mul_sqrt_of_mem_radSpan_insert
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:48.532538+00:00
-- url     : https://prove2.me/theorems/a7ebc78e-3821-4b2c-9c2f-368284152726
-- title:
--   Multi Quad: exists add mul sqrt of mem rad Span insert
-- statement:
--   Blueprint K01 (auxiliary): decomposition `L (insert p s) = L s + √p · L s`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L144-L162
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L144-L162

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad

theorem Nikodym.MultiQuad.exists_add_mul_sqrt_of_mem_radSpan_insert {s : Finset ℕ} {p : ℕ} {x : ℝ}
    (hx : x ∈ radSpan (insert p s)) :
    ∃ a ∈ radSpan s, ∃ b ∈ radSpan s, x = a + b * Real.sqrt p := by sorry
