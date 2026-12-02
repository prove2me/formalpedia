-- Prove2me | Theorems.hex_81.hex_ea.Thm_Besicovitch_IsEndpointPair_second_mem_isolation_box
-- name    : Besicovitch.IsEndpointPair.second_mem_isolation_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:55:49.095495+00:00
-- url     : https://prove2.me/theorems/81ea8690-b6af-5a14-9143-a00b0bb5380e
-- title:
--   Is Endpoint Pair: second mem isolation box
-- statement:
--   The second coordinate of an endpoint pair lies in its rational isolation box.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L64-L66
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L64-L66

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.IsEndpointPair.second_mem_isolation_box {c B : ℝ} (h : IsEndpointPair c B) :
    2873744161801659 / 10 ^ 15 < B ∧ B < 2873744161801662 / 10 ^ 15 := by sorry
