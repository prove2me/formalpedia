-- Prove2me | Theorems.hex_a9.hex_5c.Thm_QuantumKExtendibility_amplitude_damping_threshold_and_composition
-- name    : QuantumKExtendibility.amplitude_damping_threshold_and_composition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:26:58.035487+00:00
-- url     : https://prove2.me/theorems/a95c260e-ed18-5786-81c3-c3878c7a3332
-- title:
--   Amplitude damping threshold and composition: Exact amplitude damping threshold gamma >= 1 - 1/k and semigroup composition parameter
-- statement:
--   Exact amplitude damping threshold gamma >= 1 - 1/k and semigroup composition parameter
--       gamma' = 1 - k*(1 - gamma) in [0, 1] for Theorem 6.1(a):
--       (1 - gamma) <= 1/k <=> k*G >= (k - 1)*D, and D - G' = k*(D - G).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKExtendibility.amplitude_damping_threshold_and_composition` from `src/lean/QuantumKExtendibility.lean` (`ARR-2026-22A49K073S94EVV0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separat", AIRR.SCIENCE record ARR-2026-22A49K073S94EVV0, https://airr.science/papers/ARR-2026-22A49K073S94EVV0/ — src/lean/QuantumKExtendibility.lean#L519-L532

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem QuantumKExtendibility.amplitude_damping_threshold_and_composition
    (k G D : Int) (hk : 1 ≤ k) (hG : G ≤ D) :
    (k * (D - G) ≤ D ↔ (k - 1) * D ≤ k * G) ∧
    ((k - 1) * D ≤ k * G → 0 ≤ D - k * (D - G) ∧ D - k * (D - G) ≤ D) := by sorry
