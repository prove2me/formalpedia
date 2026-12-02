-- Prove2me | Theorems.hex_65.hex_78.Thm_Besicovitch_barS_mem_isolation_box
-- name    : Besicovitch.barS_mem_isolation_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:16:29.068857+00:00
-- url     : https://prove2.me/theorems/65780ccd-8b04-4d5c-b08e-8d8e942da763
-- title:
--   Besicovitch: bar S mem isolation box
-- statement:
--   The rational threshold lies in an explicit isolation box.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RationalChord.lean#L54-L56
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RationalChord.lean#L54-L56

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.barS_mem_isolation_box :
    6933999999999999 / 10 ^ 16 ≤ barS ∧ barS < 6934000000000001 / 10 ^ 16 := by sorry
