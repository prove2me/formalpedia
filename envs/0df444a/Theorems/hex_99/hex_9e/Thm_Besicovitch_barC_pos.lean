-- Prove2me | Theorems.hex_99.hex_9e.Thm_Besicovitch_barC_pos
-- name    : Besicovitch.barC_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:16:21.692885+00:00
-- url     : https://prove2.me/theorems/999ef8ee-f5f1-5aa4-81aa-667c70c99341
-- title:
--   Besicovitch: bar C pos
-- statement:
--   The rational chord is positive.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RationalChord.lean#L50-L51
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RationalChord.lean#L50-L51

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.barC_pos : 0 < barC := by sorry
