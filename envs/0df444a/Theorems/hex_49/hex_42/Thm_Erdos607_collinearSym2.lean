-- Prove2me | Theorems.hex_49.hex_42.Thm_Erdos607_collinearSym2
-- name    : Erdos607.collinearSym2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:18:37.437192+00:00
-- url     : https://prove2.me/theorems/4942621f-f484-543d-8a45-f4c6ab1fc337
-- title:
--   Erdos607: collinear Sym2
-- statement:
--   collinear p q r ↔ collinear q p r (swapping first two arguments).
--
--   Source: https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Erdos607/Proof.lean#L27-L29
-- source:
--   https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Erdos607/Proof.lean#L27-L29

module
public import Mathlib
public import Definitions.hex_e4.hex_e8.Def_Erdos607_Proof
set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open Erdos607

theorem Erdos607.collinearSym2 (p q r : ℝ × ℝ) : collinear p q r ↔ collinear q p r := by sorry
