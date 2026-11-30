-- Prove2me | Theorems.hex_d6.hex_c2.Thm_Nikodym_MultiQuad_conj_bijective
-- name    : Nikodym.MultiQuad.conj_bijective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:01:37.906679+00:00
-- url     : https://prove2.me/theorems/d6c215fc-6687-5035-a9f7-1bfe162a669f
-- title:
--   Multi Quad: conj bijective
-- statement:
--   Blueprint K02: conjugations are bijective.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L302-L304
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L302-L304

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.conj_bijective (r : Fin m → ℕ) (ε : Fin m → ℤˣ) :
    Function.Bijective (conj r ε) := by sorry
