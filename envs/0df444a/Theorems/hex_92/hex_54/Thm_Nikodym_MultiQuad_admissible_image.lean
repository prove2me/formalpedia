-- Prove2me | Theorems.hex_92.hex_54.Thm_Nikodym_MultiQuad_admissible_image
-- name    : Nikodym.MultiQuad.admissible_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:42.664759+00:00
-- url     : https://prove2.me/theorems/9254a8d8-112c-59b7-aa0a-4b511b84cedf
-- title:
--   Multi Quad: admissible image
-- statement:
--   Blueprint K01 (auxiliary): the image of an admissible `Fin m`-family is admissible.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L323-L335
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L323-L335

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.admissible_image (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) : Admissible (univ.image r) := by sorry
