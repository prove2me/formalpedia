-- Prove2me | Theorems.hex_6e.hex_5c.Thm_E607_reduction_le
-- name    : E607.reduction_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:24:25.058511+00:00
-- url     : https://prove2.me/theorems/6e5cd1a1-e9cf-5988-92cb-32e80aa942cc
-- title:
--   E607: reduction le
-- statement:
--   The achievable set is contained in (the image of) pbdProfileSets n,
--       and hence its cardinality is bounded by (pbdProfileSets n).card.
--
--   Source: https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Solution.lean#L416-L427
-- source:
--   https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Solution.lean#L416-L427

module
public import Mathlib
public import Definitions.hex_ea.hex_de.Def_Erdos607_Solution
set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open E607

theorem E607.reduction_le (n : ℕ) :
    (achievable n).ncard ≤ (pbdProfileSets n).card := by sorry
