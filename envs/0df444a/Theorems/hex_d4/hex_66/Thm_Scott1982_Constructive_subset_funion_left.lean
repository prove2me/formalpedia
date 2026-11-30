-- Prove2me | Theorems.hex_d4.hex_66.Thm_Scott1982_Constructive_subset_funion_left
-- name    : Scott1982.Constructive.subset_funion_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:08:18.39248+00:00
-- url     : https://prove2.me/theorems/d4668d3f-853d-5d2f-aff8-6001051b2456
-- title:
--   Constructive: subset funion left
-- statement:
--   The Constructive construction uses the subset funion left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Constructive.lean#L88-L88
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Constructive.lean#L88-L88

import Mathlib.Data.Finset.Basic
import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
set_option autoImplicit true
open Scott1982 Scott1982.Constructive
variable {α : Type*} [DecidableEq α]

theorem Scott1982.Constructive.subset_funion_left (u v : Finset α) : u ⊆ u ∪' v := by sorry
