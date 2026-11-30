-- Prove2me | Theorems.hex_7f.hex_f7.Thm_Nikodym_MultiQuad_ringHom_ext_order
-- name    : Nikodym.MultiQuad.ringHom_ext_order
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:47:24.11618+00:00
-- url     : https://prove2.me/theorems/7ff719a4-d2ec-50aa-8be2-4d1e5f7a15a1
-- title:
--   Multi Quad: ring Hom ext order
-- statement:
--   Two ring homs out of `𝒪_r` agree if they agree on each `gen r j` (they automatically
--   agree on `ℤ` by `map_intCast`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L192-L199
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L192-L199

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.ringHom_ext_order {R : Type*} [CommRing R] {r : Fin m → ℕ}
    {f g : Order r →+* R} (hX : ∀ j, f (gen r j) = g (gen r j)) : f = g := by sorry
