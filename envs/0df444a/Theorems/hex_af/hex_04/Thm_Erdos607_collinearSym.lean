-- Prove2me | Theorems.hex_af.hex_04.Thm_Erdos607_collinearSym
-- name    : Erdos607.collinearSym
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:24:28.411539+00:00
-- url     : https://prove2.me/theorems/af041d2c-e92e-48cb-a9fd-17d60d247b0b
-- title:
--   Erdos607: collinear Sym
-- statement:
--   collinear p q r ↔ collinear r q p (swapping outer arguments).
--
--   Source: https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Erdos607/Proof.lean#L22-L24
-- source:
--   https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Erdos607/Proof.lean#L22-L24

module
public import Mathlib
public import Definitions.hex_e4.hex_e8.Def_Erdos607_Proof
set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open Erdos607

theorem Erdos607.collinearSym (p q r : ℝ × ℝ) : collinear p q r ↔ collinear r q p := by sorry
