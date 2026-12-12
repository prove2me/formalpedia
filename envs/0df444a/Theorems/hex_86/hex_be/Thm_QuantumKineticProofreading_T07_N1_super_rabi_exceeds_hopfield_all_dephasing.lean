-- Prove2me | Theorems.hex_86.hex_be.Thm_QuantumKineticProofreading_T07_N1_super_rabi_exceeds_hopfield_all_dephasing
-- name    : QuantumKineticProofreading.T07_N1_super_rabi_exceeds_hopfield_all_dephasing
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:32:00.79404+00:00
-- url     : https://prove2.me/theorems/86be6b68-372a-5e7e-8a90-f37f0dcb3036
-- title:
--   T07 N1 super rabi exceeds hopfield all dephasing: T07: Super-Rabi Reversal (ALL finite dephasing gphi >= 0):
-- statement:
--   T07: Super-Rabi Reversal (ALL finite dephasing gphi >= 0):
--       If 4*Om^2*p > q*g^2, then eta_Q^(1)(a=0) > f^2 strictly for ALL gphi >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKineticProofreading.T07_N1_super_rabi_exceeds_hopfield_all_dephasing` from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L239-L256

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.T07_N1_super_rabi_exceeds_hopfield_all_dephasing (p q Om g gphi : Int)
    (hp : 0 < p) (hq : p < q) (hrabi : q * (g * g) < 4 * (Om * Om) * p) :
    p * p * n1DrivenDen p q Om g gphi < q * q * n1DrivenNum p Om g gphi := by sorry
