-- Prove2me | Theorems.hex_b3.hex_3f.Thm_Nikodym_MultiQuad_gen_mul_mono_of_notMem
-- name    : Nikodym.MultiQuad.gen_mul_mono_of_notMem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:25.503235+00:00
-- url     : https://prove2.me/theorems/b33ff1cc-d0a2-41f2-87b7-41b0f3175d6e
-- title:
--   Multi Quad: gen mul mono of not Mem
-- statement:
--   Blueprint K02: if `j ∉ S` then `gen j * mono S = mono (insert j S)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L79-L81
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L79-L81

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.gen_mul_mono_of_notMem (r : Fin m → ℕ) {j : Fin m} {S : Finset (Fin m)}
    (hj : j ∉ S) : gen r j * mono r S = mono r (insert j S) := by sorry
