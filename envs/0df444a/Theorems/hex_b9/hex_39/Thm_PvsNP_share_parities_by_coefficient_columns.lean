-- Prove2me | Theorems.hex_b9.hex_39.Thm_PvsNP_share_parities_by_coefficient_columns
-- name    : PvsNP.share_parities_by_coefficient_columns
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T00:36:45.850829+00:00
-- url     : https://prove2.me/theorems/b9392d32-e890-4f9d-9fac-52ad13ae0f28
-- title:
--   Several parities can share one XOR per coefficient pattern
-- statement:
--   For a finite family of Boolean parities, group input coordinates by their common coefficient column. Each output parity is the XOR of the grouped inputs from the columns that have a one in that row.
-- source:
--   Shared linear preprocessing for tail approximation by a family of affine parities.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

theorem PvsNP.share_parities_by_coefficient_columns {Row Col : Type}
    [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col]
    (coefficient : Row → Col → Bool) (bit : Col → ZMod 2) (row : Row) :
    (∑ col, if coefficient row col then bit col else 0) =
      ∑ pattern : Row → Bool, if pattern row then
        ∑ col ∈ Finset.univ.filter (fun col => (fun r => coefficient r col) = pattern), bit col
      else 0 := by sorry
