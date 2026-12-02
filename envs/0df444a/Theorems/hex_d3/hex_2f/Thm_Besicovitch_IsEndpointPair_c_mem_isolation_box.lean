-- Prove2me | Theorems.hex_d3.hex_2f.Thm_Besicovitch_IsEndpointPair_c_mem_isolation_box
-- name    : Besicovitch.IsEndpointPair.c_mem_isolation_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:55:49.07168+00:00
-- url     : https://prove2.me/theorems/d32f48e1-4f9f-54d8-a527-d7b26edfc466
-- title:
--   Is Endpoint Pair: c mem isolation box
-- statement:
--   The first coordinate of an endpoint pair lies in its rational isolation box.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L59-L61
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L59-L61

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.IsEndpointPair.c_mem_isolation_box {c B : ℝ} (h : IsEndpointPair c B) :
    13866128436518096 / 10 ^ 16 < c ∧ c < 13866128436518100 / 10 ^ 16 := by sorry
