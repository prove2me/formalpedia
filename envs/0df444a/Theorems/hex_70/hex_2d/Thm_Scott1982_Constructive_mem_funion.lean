-- Prove2me | Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
-- name    : Scott1982.Constructive.mem_funion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:08:16.70498+00:00
-- url     : https://prove2.me/theorems/702d05d9-86f1-5a38-a1e2-1db74afbf060
-- title:
--   Constructive: mem funion
-- statement:
--   The Constructive construction uses the mem funion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Constructive.lean#L79-L80
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Constructive.lean#L79-L80

import Mathlib.Data.Finset.Basic
import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
set_option autoImplicit true
open Scott1982 Scott1982.Constructive
variable {α : Type*} [DecidableEq α]

theorem Scott1982.Constructive.mem_funion {a : α} {u v : Finset α} :
    a ∈ u ∪' v ↔ a ∈ u ∨ a ∈ v := by sorry
