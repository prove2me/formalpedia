-- Prove2me | Theorems.hex_a3.hex_ca.Thm_QuantumWassersteinQEC_ghz_qubit_closed_form_table
-- name    : QuantumWassersteinQEC.ghz_qubit_closed_form_table
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:47:13.393733+00:00
-- url     : https://prove2.me/theorems/a3ca7d43-6a55-5d1d-88af-402b12346b29
-- title:
--   Ghz qubit closed form table: Exact closed-form verification for `W₁(|GHZ_{n,2}⟩, I/2ⁿ) = n/2 - (n/2ⁿ)C(n-1, ⌊n/2⌋) + 1/2ⁿ`:
-- statement:
--   Exact closed-form verification for `W₁(|GHZ_{n,2}⟩, I/2ⁿ) = n/2 - (n/2ⁿ)C(n-1, ⌊n/2⌋) + 1/2ⁿ`:
--       cross-checks direct `2^n`-string summation for `n = 2..5` and binomial summation for `n = 2..10`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.ghz_qubit_closed_form_table` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L315-L323

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.ghz_qubit_closed_form_table :
    ([2, 3, 4, 5] : List Nat).all (fun n =>
      ghzQubitMismatchSum n == ghzQubitBinomMismatch n) = true ∧
    ([2, 3, 4, 5, 6, 7, 8, 9, 10] : List Nat).all (fun n =>
      2 * (ghzQubitBinomMismatch n + 1) ==
      n * (2 ^ n) - 2 * n * binom (n - 1) (n / 2) + 2) = true := by sorry
