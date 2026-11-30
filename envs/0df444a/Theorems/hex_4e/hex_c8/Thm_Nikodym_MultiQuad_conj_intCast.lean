-- Prove2me | Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
-- name    : Nikodym.MultiQuad.conj_intCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:56:08.055052+00:00
-- url     : https://prove2.me/theorems/4ec8aa4e-0d45-5b22-a5d3-921d501e0aaf
-- title:
--   Multi Quad: conj int Cast
-- statement:
--   Blueprint K02: conjugations fix integers.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L257-L258
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L257-L258

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.conj_intCast (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (z : ℤ) : conj r ε z = z := by sorry
