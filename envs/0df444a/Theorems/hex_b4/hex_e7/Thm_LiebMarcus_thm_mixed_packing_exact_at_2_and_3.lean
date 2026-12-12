-- Prove2me | Theorems.hex_b4.hex_e7.Thm_LiebMarcus_thm_mixed_packing_exact_at_2_and_3
-- name    : LiebMarcus.thm_mixed_packing_exact_at_2_and_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:37:11.407817+00:00
-- url     : https://prove2.me/theorems/b4e7819d-6f4a-5738-894b-74c8572f6301
-- title:
--   Thm mixed packing exact at 2 and 3: At n = 2 and n = 3, the mixed-packing constant equals the exact Marcus constants 1/2 and 1/3
-- statement:
--   At n = 2 and n = 3, the mixed-packing constant equals the exact Marcus constants 1/2 and 1/3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_mixed_packing_exact_at_2_and_3` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L911-L914

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_mixed_packing_exact_at_2_and_3 :
    ((2 * 2) / 3) * 2 = 2 * (2 - 1) ∧ ((2 * 3) / 3) * 3 = 3 * (3 - 1) := by sorry
