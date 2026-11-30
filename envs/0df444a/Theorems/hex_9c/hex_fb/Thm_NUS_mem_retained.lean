-- Prove2me | Theorems.hex_9c.hex_fb.Thm_NUS_mem_retained
-- name    : NUS.mem_retained
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:57:31.243264+00:00
-- url     : https://prove2.me/theorems/9cfb0b29-8931-4db9-8706-b20f0af959ad
-- title:
--   NUS: mem retained
-- statement:
--   The NUS construction uses the mem retained property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L666-L669
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L666-L669

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem NUS.mem_retained {F : Finset (Configuration V)} {σ : V → Bool}
    {c : Configuration V} :
    c ∈ retained F σ ↔ c ∈ F ∧ σ c.j = true ∧ ∀ v ∈ c.τ, σ v = false := by sorry
