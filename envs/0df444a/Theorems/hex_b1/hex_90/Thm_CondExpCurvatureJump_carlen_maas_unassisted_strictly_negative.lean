-- Prove2me | Theorems.hex_b1.hex_90.Thm_CondExpCurvatureJump_carlen_maas_unassisted_strictly_negative
-- name    : CondExpCurvatureJump.carlen_maas_unassisted_strictly_negative
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:27:36.564903+00:00
-- url     : https://prove2.me/theorems/b190de42-3b4a-52d3-be19-5e2ac9e87f7b
-- title:
--   Carlen maas unassisted strictly negative: Universal interval certification over EVERY rational `u = num/den` in `[10000/23026, 10000/23025]`:
-- statement:
--   Universal interval certification over EVERY rational `u = num/den` in `[10000/23026, 10000/23025]`:
--       proves BOTH `A(u) > 0` AND `25 * B(u) + A(u) < 0` (hence `κ_CM(L_{1/2, U_{1/20}}) < -1/25 < 0`)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CondExpCurvatureJump.carlen_maas_unassisted_strictly_negative` from `lean/CondExpCurvatureJump.lean` (`ARR-2026-19FNZZM8CH9RBRVW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations", AIRR.SCIENCE record ARR-2026-19FNZZM8CH9RBRVW, https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/ — lean/CondExpCurvatureJump.lean#L320-L363

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem CondExpCurvatureJump.carlen_maas_unassisted_strictly_negative (num den : Int)
    (hden : 0 < den)
    (hlo : 10000 * den ≤ 23026 * num)
    (hhi : 23025 * num ≤ 10000 * den) :
    0 < cmA_scaled num den ∧
    25 * cmB_scaled num den + den * cmA_scaled num den < 0 := by sorry
