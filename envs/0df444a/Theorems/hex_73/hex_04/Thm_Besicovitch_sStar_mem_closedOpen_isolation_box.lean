-- Prove2me | Theorems.hex_73.hex_04.Thm_Besicovitch_sStar_mem_closedOpen_isolation_box
-- name    : Besicovitch.sStar_mem_closedOpen_isolation_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:55:59.308459+00:00
-- url     : https://prove2.me/theorems/7304af2a-d361-5b8e-b1b0-660d5f028478
-- title:
--   Besicovitch: s Star mem closed Open isolation box
-- statement:
--   Existence of an endpoint pair places `sStar` in a closed-open rational interval.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L233-L244
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L233-L244

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.sStar_mem_closedOpen_isolation_box (h : ∃ c B : ℝ, IsEndpointPair c B) :
    6933064218259048 / 10 ^ 16 ≤ sStar ∧
      sStar < 6933064218259050 / 10 ^ 16 := by sorry
