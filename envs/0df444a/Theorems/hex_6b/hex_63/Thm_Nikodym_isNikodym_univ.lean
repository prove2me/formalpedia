-- Prove2me | Theorems.hex_6b.hex_63.Thm_Nikodym_isNikodym_univ
-- name    : Nikodym.isNikodym_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:34.217768+00:00
-- url     : https://prove2.me/theorems/6b63aeda-5bbc-432e-bd47-b671969c17cb
-- title:
--   Nikodym: is Nikodym univ
-- statement:
--   A trivial example: for `n > 0`, the whole space `𝔽_qⁿ` is a Nikodym set.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Definition.lean#L31-L33
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Definition.lean#L31-L33

import Mathlib
import Definitions.hex_71.hex_96.Def_Nikodym_Definition
set_option autoImplicit true
open Nikodym

theorem Nikodym.isNikodym_univ {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n) :
    IsNikodym (Finset.univ : Finset (Fin n → F)) := by sorry
