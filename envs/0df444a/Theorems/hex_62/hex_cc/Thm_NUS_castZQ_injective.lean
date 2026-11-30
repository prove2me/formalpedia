-- Prove2me | Theorems.hex_62.hex_cc.Thm_NUS_castZQ_injective
-- name    : NUS.castZQ_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:21:36.113111+00:00
-- url     : https://prove2.me/theorems/62cc0197-e9e0-4651-a763-0cb0c7a36ec6
-- title:
--   NUS: cast ZQ injective
-- statement:
--   The NUS construction uses the cast ZQ injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L187-L192
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L187-L192

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.castZQ_injective {n : ℕ} : Function.Injective (castZQ (n := n)) := by sorry
