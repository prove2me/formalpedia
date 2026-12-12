-- Prove2me | Theorems.hex_66.hex_92.Thm_StabilizerExtentGeometry_pow_succ_mul
-- name    : StabilizerExtentGeometry.pow_succ_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:58:09.093708+00:00
-- url     : https://prove2.me/theorems/66921f33-c305-5abe-b94d-9958606324fb
-- title:
--   Pow succ mul (ARR-2026-1QCYDHC8HD83JB5A)
-- statement:
--   Formalized theorem `StabilizerExtentGeometry.pow_succ_mul` from **Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Complete Qudit Strange-Norrell Dichotomy** (`ARR-2026-1QCYDHC8HD83JB5A`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L15-L20

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.pow_succ_mul (b n : Nat) (hn : 1 ≤ n) : b ^ n = b * b ^ (n - 1) := by sorry
