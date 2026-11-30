-- Prove2me | Theorems.hex_7e.hex_9f.Thm_Nikodym_MultiQuad_reduce_intCast
-- name    : Nikodym.MultiQuad.reduce_intCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:35:41.083613+00:00
-- url     : https://prove2.me/theorems/7e9f9505-89d9-534b-836d-7e57d605dd1b
-- title:
--   Multi Quad: reduce int Cast
-- statement:
--   Blueprint L02: reduction sends integers to themselves.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Legendre.lean#L88-L91
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Legendre.lean#L88-L91

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
set_option autoImplicit true
open MvPolynomial
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.reduce_intCast (r : Fin m → ℕ) {F : Type*} [Field F] (s : Fin m → F)
    (hs : ∀ j, s j ^ 2 = (r j : F)) (z : ℤ) :
    reduce r s hs z = z := by sorry
