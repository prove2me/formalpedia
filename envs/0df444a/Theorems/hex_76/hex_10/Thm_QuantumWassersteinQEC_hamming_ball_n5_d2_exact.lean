-- Prove2me | Theorems.hex_76.hex_10.Thm_QuantumWassersteinQEC_hamming_ball_n5_d2_exact
-- name    : QuantumWassersteinQEC.hamming_ball_n5_d2_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:46:26.521641+00:00
-- url     : https://prove2.me/theorems/7610370d-07ca-5bc8-b435-156de5d400e9
-- title:
--   Hamming ball n5 d2 exact: Exact quantum Hamming-ball lower bound for `n = 5, d = 2`:
-- statement:
--   Exact quantum Hamming-ball lower bound for `n = 5, d = 2`:
--       ball sizes `1`, `1 + 15 = 16`, `min(32, 16 + 90) = 32`, yielding
--       `((32 - 1) + (32 - 16)) / 32 = 47 / 32`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.hamming_ball_n5_d2_exact` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L206-L215

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.hamming_ball_n5_d2_exact :
    let d5 : Nat := 2 ^ 5
    let b0 : Nat := 1
    let b1 : Nat := 1 + 5 * (2 ^ 2 - 1)
    let b2 : Nat := 1 + 5 * (2 ^ 2 - 1) + 10 * (2 ^ 2 - 1) ^ 2
    b0 = 1 ∧ b1 = 16 ∧ d5 ≤ b2 ∧ (d5 - b0) + (d5 - b1) = 47 ∧ d5 = 32 := by sorry
