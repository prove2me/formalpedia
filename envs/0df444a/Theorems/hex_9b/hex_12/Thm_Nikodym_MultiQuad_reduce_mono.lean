-- Prove2me | Theorems.hex_9b.hex_12.Thm_Nikodym_MultiQuad_reduce_mono
-- name    : Nikodym.MultiQuad.reduce_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:18.911388+00:00
-- url     : https://prove2.me/theorems/9b129e27-099b-45ad-b77f-07f0d71a91bb
-- title:
--   Multi Quad: reduce mono
-- statement:
--   Blueprint L02: reduction of a monomial is the product of the chosen square roots.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Legendre.lean#L94-L97
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Legendre.lean#L94-L97

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
set_option autoImplicit true
open MvPolynomial
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.reduce_mono (r : Fin m → ℕ) {F : Type*} [Field F] (s : Fin m → F)
    (hs : ∀ j, s j ^ 2 = (r j : F)) (S : Finset (Fin m)) :
    reduce r s hs (mono r S) = ∏ j ∈ S, s j := by sorry
