-- Prove2me | Theorems.hex_61.hex_e1.Thm_NUS_exists_enum
-- name    : NUS.exists_enum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:29:32.926861+00:00
-- url     : https://prove2.me/theorems/61e16e98-7f02-5092-ae29-0316d4fb2afb
-- title:
--   NUS: exists enum
-- statement:
--   Any finite set can be enumerated by an embedding of `Fin`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Main.lean#L26-L38
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Main.lean#L26-L38

import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Definitions.hex_fd.hex_26.Def_NUSLean_Main
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.exists_enum {γ : Type*} (B : Finset γ) :
    ∃ a : Fin B.card ↪ γ, Finset.univ.map a = B := by sorry
