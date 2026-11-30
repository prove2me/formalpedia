-- Prove2me | Theorems.hex_5e.hex_6d.Thm_Scott1982_Constructive_subset_funion_right
-- name    : Scott1982.Constructive.subset_funion_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:08:20.688848+00:00
-- url     : https://prove2.me/theorems/5e6da6a9-f778-50d3-af12-73054ab57375
-- title:
--   Constructive: subset funion right
-- statement:
--   The Constructive construction uses the subset funion right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Constructive.lean#L90-L90
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Constructive.lean#L90-L90

import Mathlib.Data.Finset.Basic
import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
set_option autoImplicit true
open Scott1982 Scott1982.Constructive
variable {α : Type*} [DecidableEq α]

theorem Scott1982.Constructive.subset_funion_right (u v : Finset α) : v ⊆ u ∪' v := by sorry
