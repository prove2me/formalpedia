-- Prove2me | Theorems.hex_9e.hex_52.Thm_NUS_exists_fiberwise_derangement
-- name    : NUS.exists_fiberwise_derangement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:31:05.602534+00:00
-- url     : https://prove2.me/theorems/9e52a654-b2fc-46e0-aa53-6893bea162d3
-- title:
--   NUS: exists fiberwise derangement
-- statement:
--   If every point of a finite type has a distinct mate in the same fiber of `f`, then
--   there is a fixed-point-free permutation preserving the fibers of `f`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Derangement.lean#L29-L48
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Derangement.lean#L29-L48

import Mathlib
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
set_option autoImplicit false
open NUS

theorem NUS.exists_fiberwise_derangement {α β : Type*} [Fintype α] [DecidableEq α]
    (f : α → β) (h : ∀ x, ∃ y, y ≠ x ∧ f y = f x) :
    ∃ π : Equiv.Perm α, (∀ x, f (π x) = f x) ∧ ∀ x, π x ≠ x := by sorry
