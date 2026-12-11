-- Prove2me | Theorems.hex_a0.hex_d3.Thm_QuantumKExtendibility_supermultiplicativity_gap_exact_identity
-- name    : QuantumKExtendibility.supermultiplicativity_gap_exact_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:25:10.079845+00:00
-- url     : https://prove2.me/theorems/a0d303b6-93c3-5b89-a940-774f462ffd2c
-- title:
--   Supermultiplicativity gap exact identity: Exact universal strict supermultiplicativity identity for Theorem 2.1 (Corollary 2.1):
-- statement:
--   Exact universal strict supermultiplicativity identity for Theorem 2.1 (Corollary 2.1):
--       F_k(|psi_1> x |psi_2>) - F_k(|psi_1>) * F_k(|psi_2>) = (k - 1)(1 - p_0)(1 - q_0) / k^2 > 0
--       for all k >= 2 and all entangled states (P0 < D1, Q0 < D2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKExtendibility.supermultiplicativity_gap_exact_identity` from `src/lean/QuantumKExtendibility.lean` (`ARR-2026-22A49K073S94EVV0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separat", AIRR.SCIENCE record ARR-2026-22A49K073S94EVV0, https://airr.science/papers/ARR-2026-22A49K073S94EVV0/ — src/lean/QuantumKExtendibility.lean#L146-L174

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem QuantumKExtendibility.supermultiplicativity_gap_exact_identity (k P0 D1 Q0 D2 : Int) :
    k * ((k - 1) * (P0 * Q0) + D1 * D2) - ((k - 1) * P0 + D1) * ((k - 1) * Q0 + D2) =
      (k - 1) * (D1 - P0) * (D2 - Q0) := by sorry
