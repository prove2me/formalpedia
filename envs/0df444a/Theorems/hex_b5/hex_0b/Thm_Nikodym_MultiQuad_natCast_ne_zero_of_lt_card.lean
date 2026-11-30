-- Prove2me | Theorems.hex_b5.hex_0b.Thm_Nikodym_MultiQuad_natCast_ne_zero_of_lt_card
-- name    : Nikodym.MultiQuad.natCast_ne_zero_of_lt_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:56:13.191329+00:00
-- url     : https://prove2.me/theorems/b50b754f-576b-5dd2-b6bb-37417b2caea6
-- title:
--   Multi Quad: nat Cast ne zero of lt card
-- statement:
--   Blueprint L01: a prime strictly smaller than `|F|` remains nonzero in a
--   prime-cardinality field `F`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Legendre.lean#L35-L43
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Legendre.lean#L35-L43

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
set_option autoImplicit true
open MvPolynomial
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.natCast_ne_zero_of_lt_card {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hlt : ℓ < Fintype.card F) : (ℓ : F) ≠ 0 := by sorry
