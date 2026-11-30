-- Prove2me | Theorems.hex_9f.hex_70.Thm_NUS_abs_det_le_prod_row_l1
-- name    : NUS.abs_det_le_prod_row_l1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:28:02.196822+00:00
-- url     : https://prove2.me/theorems/9f700c83-ede4-5f58-beb5-d49969994dc6
-- title:
--   NUS: abs det le prod row l1
-- statement:
--   **Determinant `ℓ¹` bound.**  The determinant of an integer matrix is at most the
--   product of the `ℓ¹`-norms of its rows.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L51-L55
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L51-L55

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.abs_det_le_prod_row_l1 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) :
    |A.det| ≤ ∏ r, ∑ c, |A r c| := by sorry
