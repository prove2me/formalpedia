-- Prove2me | Theorems.hex_56.hex_0d.Thm_Scott1982_Constructive_funion_subset_iff
-- name    : Scott1982.Constructive.funion_subset_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:08:18.782928+00:00
-- url     : https://prove2.me/theorems/560d243a-1089-5ea7-b40f-a6f4345734e2
-- title:
--   Constructive: funion subset iff
-- statement:
--   Universal property of the union: `u ∪' v ⊆ w` iff both `u ⊆ w` and `v ⊆ w`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Constructive.lean#L93-L100
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Constructive.lean#L93-L100

import Mathlib.Data.Finset.Basic
import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
set_option autoImplicit true
open Scott1982 Scott1982.Constructive
variable {α : Type*} [DecidableEq α]

theorem Scott1982.Constructive.funion_subset_iff {u v w : Finset α} : u ∪' v ⊆ w ↔ u ⊆ w ∧ v ⊆ w := by sorry
