-- Prove2me | Theorems.hex_64.hex_68.Thm_NUS_exists_large_retained
-- name    : NUS.exists_large_retained
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:57:39.496388+00:00
-- url     : https://prove2.me/theorems/64685ef5-96cc-4085-bb0c-46d86aa58aaa
-- title:
--   NUS: exists large retained
-- statement:
--   Some bipartition retains at least one eighth of any configuration family.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L672-L723
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L672-L723

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem NUS.exists_large_retained (F : Finset (Configuration V)) :
    ∃ σ : V → Bool, F.card ≤ 8 * (retained F σ).card := by sorry
