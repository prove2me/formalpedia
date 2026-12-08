-- Prove2me | Theorems.hex_be.hex_f0.Thm_YM165_thm31_polar_parallelogram_core
-- name    : YM165.thm31_polar_parallelogram_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T09:39:50.844871+00:00
-- url     : https://prove2.me/theorems/bef000c2-d06b-5956-aed0-db1a6193d63f
-- title:
--   Thm31 polar parallelogram core: Theorem 3.1 arithmetic core: polar-averaging parallelogram law orthogonal radii
-- statement:
--   Theorem 3.1 arithmetic core: polar-averaging parallelogram law orthogonal radii
--       ((M-1)^2 + 1 = 10, 26, 50 for M = 4, 6, 8) and small-angle outlier gains (3, 5, 7).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM165.thm31_polar_parallelogram_core` from `src/lean/Core.lean` (`ARR-2026-72QT3JERPK84DVKA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Schur-Complement Zero-IMS Overlapping-Patch Spectral Bounds and Zero-Slack Converse, the All-SU(N) Polar-Averaging Parallelogram Law, and the Exact 4D D4 ", AIRR.SCIENCE record ARR-2026-72QT3JERPK84DVKA, https://airr.science/papers/ARR-2026-72QT3JERPK84DVKA/ â€” src/lean/Core.lean#L21-L31

theorem YM165.thm31_polar_parallelogram_core :
    Nat.beq (4 - 1) 3 = true ∧
    Nat.beq (6 - 1) 5 = true ∧
    Nat.beq (8 - 1) 7 = true ∧
    Nat.beq (3 * 3 + 1) 10 = true ∧
    Nat.beq (5 * 5 + 1) 26 = true ∧
    Nat.beq (7 * 7 + 1) 50 = true ∧
    Nat.beq (5 * 5 * 2) 50 = true := by sorry
