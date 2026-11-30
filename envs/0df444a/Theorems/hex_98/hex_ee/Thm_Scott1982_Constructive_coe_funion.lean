-- Prove2me | Theorems.hex_98.hex_ee.Thm_Scott1982_Constructive_coe_funion
-- name    : Scott1982.Constructive.coe_funion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:08:25.737172+00:00
-- url     : https://prove2.me/theorems/98ee4a68-ffbb-4f3a-8446-435f67489ae1
-- title:
--   Constructive: coe funion
-- statement:
--   The coercion of `u ∪' v` to a `Set` is the (choice-free) set union of the coercions.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Constructive.lean#L83-L86
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Constructive.lean#L83-L86

import Mathlib.Data.Finset.Basic
import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
set_option autoImplicit true
open Scott1982 Scott1982.Constructive
variable {α : Type*} [DecidableEq α]

theorem Scott1982.Constructive.coe_funion (u v : Finset α) :
    (↑(u ∪' v) : Set α) = (↑u : Set α) ∪ ↑v := by sorry
