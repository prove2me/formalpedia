-- Prove2me | Theorems.hex_93.hex_69.Thm_E607_collinearCyclic
-- name    : E607.collinearCyclic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:18:48.093945+00:00
-- url     : https://prove2.me/theorems/93696a74-2477-5c39-b2c4-6d4232ed911f
-- title:
--   E607: collinear Cyclic
-- statement:
--   collinear p x y ↔ collinear x y p (cyclic invariance).
--
--   Source: https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Solution.lean#L66-L68
-- source:
--   https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Solution.lean#L66-L68

module
public import Mathlib
public import Definitions.hex_ea.hex_de.Def_Erdos607_Solution
set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open E607

theorem E607.collinearCyclic (p x y : ℝ × ℝ) : collinear p x y ↔ collinear x y p := by sorry
