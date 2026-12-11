-- Prove2me | Theorems.hex_92.hex_d7.Thm_CondExpCurvatureJump_universal_minus_one_shift_int
-- name    : CondExpCurvatureJump.universal_minus_one_shift_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:25:34.231646+00:00
-- url     : https://prove2.me/theorems/92d75303-5cd5-54f3-8f3e-c82618a43fdc
-- title:
--   Universal minus one shift int: Exact Universal `-1` Shift Identity between single conditional expectation
-- statement:
--   Exact Universal `-1` Shift Identity between single conditional expectation
--       curvature `κ_single(R) = (3 + R) / (2 * (1 + R))` and slow-mode mixed
--       curvature `κ_mix(R) = (1 - R) / (2 * (1 + R))`: cleared-denominator identity
--       `(3 + R) - (1 - R) = 2 * (1 + R)` for all `R : Int`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CondExpCurvatureJump.universal_minus_one_shift_int` from `lean/CondExpCurvatureJump.lean` (`ARR-2026-19FNZZM8CH9RBRVW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations", AIRR.SCIENCE record ARR-2026-19FNZZM8CH9RBRVW, https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/ — lean/CondExpCurvatureJump.lean#L36-L42

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem CondExpCurvatureJump.universal_minus_one_shift_int (R : Int) :
    (3 + R) - (1 - R) = 2 * (1 + R) := by sorry
