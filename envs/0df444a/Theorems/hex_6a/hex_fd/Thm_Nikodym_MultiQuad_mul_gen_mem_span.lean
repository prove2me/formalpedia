-- Prove2me | Theorems.hex_6a.hex_fd.Thm_Nikodym_MultiQuad_mul_gen_mem_span
-- name    : Nikodym.MultiQuad.mul_gen_mem_span
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:04.322209+00:00
-- url     : https://prove2.me/theorems/6afd471c-9dd2-4e4a-9c10-9cc7599a6d88
-- title:
--   Multi Quad: mul gen mem span
-- statement:
--   The `ℤ`-span of `{mono S}` is closed under multiplication by `gen r j`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L89-L108
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L89-L108

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.mul_gen_mem_span (r : Fin m → ℕ) (j : Fin m) {x : Order r}
    (hx : x ∈ Submodule.span ℤ (Set.range (mono r))) :
    gen r j * x ∈ Submodule.span ℤ (Set.range (mono r)) := by sorry
