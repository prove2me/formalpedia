-- Prove2me | Theorems.hex_a1.hex_94.Thm_NUS_abs_det_le_prod_col_l1
-- name    : NUS.abs_det_le_prod_col_l1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:59.188643+00:00
-- url     : https://prove2.me/theorems/a194892f-5439-4a45-ac1a-c1cea8e7b262
-- title:
--   NUS: abs det le prod col l1
-- statement:
--   The determinant is at most the product of the column `ℓ¹`-norms.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L26-L47
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L26-L47

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.abs_det_le_prod_col_l1 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) :
    |A.det| ≤ ∏ c, ∑ r, |A r c| := by sorry
