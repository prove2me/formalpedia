-- Prove2me | Theorems.hex_da.hex_c7.Thm_LiebMarcus_sumRange_split_zero
-- name    : LiebMarcus.sumRange_split_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:38:16.364503+00:00
-- url     : https://prove2.me/theorems/dac72065-0a72-590f-9041-0a9370b06d95
-- title:
--   Sum Range split zero (ARR-2026-2QFNHA1BMR8MTBCX)
-- statement:
--   Formalized theorem `LiebMarcus.sumRange_split_zero` from **An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope** (`ARR-2026-2QFNHA1BMR8MTBCX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L306-L312

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.sumRange_split_zero (m : Nat) (g : Nat → Nat) :
    sumRange g (m + 1) = g 0 + sumRange (fun k => g (k + 1)) m := by sorry
