-- Prove2me | Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
-- name    : Nikodym.MultiQuad.conj_gen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:56:08.080385+00:00
-- url     : https://prove2.me/theorems/a24fbc95-dabf-51d9-a5f2-3cc19f13af6b
-- title:
--   Multi Quad: conj gen
-- statement:
--   Blueprint K02: `τ_ε(gen j) = εⱼ gen j`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L251-L253
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L251-L253

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.conj_gen (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (j : Fin m) :
    conj r ε (gen r j) = ((ε j : ℤ) : Order r) * gen r j := by sorry
