-- Prove2me | Theorems.hex_9e.hex_3e.Thm_FD1D_abs_sub_le_one_of_mem_unit
-- name    : FD1D.abs_sub_le_one_of_mem_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:29.42915+00:00
-- url     : https://prove2.me/theorems/9e3ed1f0-f786-4a31-865c-78ae85b292ac
-- title:
--   FD1 D: abs sub le one of mem unit
-- statement:
--   Unit-interval points are at distance at most one.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L242-L247
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L242-L247

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.abs_sub_le_one_of_mem_unit {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |x - y| ≤ 1 := by sorry
