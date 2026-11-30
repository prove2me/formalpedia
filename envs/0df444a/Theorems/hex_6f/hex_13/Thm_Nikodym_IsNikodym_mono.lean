-- Prove2me | Theorems.hex_6f.hex_13.Thm_Nikodym_IsNikodym_mono
-- name    : Nikodym.IsNikodym.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:22.423131+00:00
-- url     : https://prove2.me/theorems/6f13f530-ed4d-48b4-8e70-d0763b0f0f48
-- title:
--   Is Nikodym: mono
-- statement:
--   Supersets of Nikodym sets are Nikodym.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Definition.lean#L36-L39
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Definition.lean#L36-L39

import Mathlib
import Definitions.hex_71.hex_96.Def_Nikodym_Definition
set_option autoImplicit true
open Nikodym

theorem Nikodym.IsNikodym.mono {F : Type*} [Field F] [Fintype F] {n : ℕ} {S T : Finset (Fin n → F)}
    (hS : IsNikodym S) (hST : S ⊆ T) : IsNikodym T := by sorry
