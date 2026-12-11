-- Prove2me | Theorems.hex_67.hex_65.Thm_SchurWeylQmc_kn_entanglement_excess_divisible
-- name    : SchurWeylQmc.kn_entanglement_excess_divisible
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:05:45.538897+00:00
-- url     : https://prove2.me/theorems/67658121-8a14-5072-aa06-98ea5139e21c
-- title:
--   Kn entanglement excess divisible: Exact `K_n` entanglement excess when `n = q * d` (`d | n`):
-- statement:
--   Exact `K_n` entanglement excess when `n = q * d` (`d | n`):
--       `4 * QMC_d(K_n) - 4 * PROD_d(K_n) = n * (d - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.kn_entanglement_excess_divisible` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L369-L376

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.kn_entanglement_excess_divisible (q d : Int) :
    let n := q * d
    let qmc4 := n * (n - 1) - q * d * (q - d)
    let prod4 := q * q * d * (d - 1)
    qmc4 - prod4 = n * (d - 1) := by sorry
