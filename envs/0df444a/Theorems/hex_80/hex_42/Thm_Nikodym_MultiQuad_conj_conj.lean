-- Prove2me | Theorems.hex_80.hex_42.Thm_Nikodym_MultiQuad_conj_conj
-- name    : Nikodym.MultiQuad.conj_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:13:00.02714+00:00
-- url     : https://prove2.me/theorems/8042d48d-47cf-5ceb-a5d4-c2c27d33b49d
-- title:
--   Multi Quad: conj conj
-- statement:
--   Blueprint K02: each conjugation is an involution.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L291-L294
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L291-L294

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.conj_conj (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (x : Order r) :
    conj r ε (conj r ε x) = x := by sorry
