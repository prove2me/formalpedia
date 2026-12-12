-- Prove2me | Theorems.hex_ae.hex_4a.Thm_LiebMarcus_sumRange_succ
-- name    : LiebMarcus.sumRange_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:35:30.076262+00:00
-- url     : https://prove2.me/theorems/ae4ab29a-caca-5d21-a6aa-5c48a41a35af
-- title:
--   Sum Range succ (ARR-2026-2QFNHA1BMR8MTBCX)
-- statement:
--   Formalized theorem `LiebMarcus.sumRange_succ` from **An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope** (`ARR-2026-2QFNHA1BMR8MTBCX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L40-L41

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.sumRange_succ (f : Nat → Nat) (n : Nat) :
    sumRange f (n + 1) = sumRange f n + f n := by sorry
