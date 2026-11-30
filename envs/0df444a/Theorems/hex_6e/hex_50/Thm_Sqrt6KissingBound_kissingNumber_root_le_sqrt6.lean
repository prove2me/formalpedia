-- Prove2me | Theorems.hex_6e.hex_50.Thm_Sqrt6KissingBound_kissingNumber_root_le_sqrt6
-- name    : Sqrt6KissingBound.kissingNumber_root_le_sqrt6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T06:17:58.356795+00:00
-- url     : https://prove2.me/theorems/6e50eb6e-77af-5c17-a337-f42e93953626
-- title:
--   Sqrt6 Kissing Bound: kissing Number root le sqrt6
-- statement:
--   The dimensional root of the actual kissing number satisfies the universal bound.
--
--   Source: https://github.com/sebastienpalcoux/sqrt6-kissing-bound/blob/cc87870ad897f0fe15e3cdffd3d7acd15f0c1ba9/Sqrt6KissingBound/KissingNumber.lean#L79-L83
-- source:
--   https://github.com/sebastienpalcoux/sqrt6-kissing-bound/blob/cc87870ad897f0fe15e3cdffd3d7acd15f0c1ba9/Sqrt6KissingBound/KissingNumber.lean#L79-L83

import Definitions.hex_93.hex_1f.Def_Sqrt6KissingBound_Optimality
import Mathlib.Data.Nat.Find
import Definitions.hex_28.hex_47.Def_Sqrt6KissingBound_KissingNumber
set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section

theorem Sqrt6KissingBound.kissingNumber_root_le_sqrt6 {n : ℕ} (hn : 1 ≤ n) :
    (kissingNumber n : ℝ) ^ ((n : ℝ)⁻¹) ≤ Real.sqrt 6 := by sorry
