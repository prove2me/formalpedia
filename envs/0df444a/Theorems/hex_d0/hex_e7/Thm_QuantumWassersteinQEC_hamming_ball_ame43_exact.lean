-- Prove2me | Theorems.hex_d0.hex_e7.Thm_QuantumWassersteinQEC_hamming_ball_ame43_exact
-- name    : QuantumWassersteinQEC.hamming_ball_ame43_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:46:32.537999+00:00
-- url     : https://prove2.me/theorems/d0e7e9c7-7f1a-5c9d-b654-32f7049c3411
-- title:
--   Hamming ball ame43 exact: Exact quantum Hamming-ball lower bound for `n = 4, d = 3` (`AME(4,3) = [[4,0,3]]₃`):
-- statement:
--   Exact quantum Hamming-ball lower bound for `n = 4, d = 3` (`AME(4,3) = [[4,0,3]]₃`):
--       ball sizes `1`, `1 + 4·8 = 33`, `min(81, 33 + 6·64) = 81`, yielding
--       `((81 - 1) + (81 - 33)) / 81 = 128 / 81`, saturated identically by `AME(4,3)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.hamming_ball_ame43_exact` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L217-L226

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.hamming_ball_ame43_exact :
    let d4 : Nat := 3 ^ 4
    let b0 : Nat := 1
    let b1 : Nat := 1 + 4 * (3 ^ 2 - 1)
    let b2 : Nat := 1 + 4 * (3 ^ 2 - 1) + 6 * (3 ^ 2 - 1) ^ 2
    b0 = 1 ∧ b1 = 33 ∧ d4 ≤ b2 ∧ (d4 - b0) + (d4 - b1) = 128 ∧ d4 = 81 := by sorry
