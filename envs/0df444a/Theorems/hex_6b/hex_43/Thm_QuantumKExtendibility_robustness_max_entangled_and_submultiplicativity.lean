-- Prove2me | Theorems.hex_6b.hex_43.Thm_QuantumKExtendibility_robustness_max_entangled_and_submultiplicativity
-- name    : QuantumKExtendibility.robustness_max_entangled_and_submultiplicativity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:25:55.751598+00:00
-- url     : https://prove2.me/theorems/6b438781-b184-59f9-a7f7-2650253c87b5
-- title:
--   Robustness max entangled and submultiplicativity: Exact maximally entangled ceiling < k and strict two-copy submultiplicativity of 1 + R_k^g:
-- statement:
--   Exact maximally entangled ceiling < k and strict two-copy submultiplicativity of 1 + R_k^g:
--       For all d >= 2, k >= 2:
--         (1) k*d / (k + d - 1) < k, AND
--         (2) (k*d^2)/(k + d^2 - 1) < (k*d/(k + d - 1))^2, cleared as (k + d - 1)^2 < k*(k + d^2 - 1),
--             via the exact surplus k*(k + d^2 - 1) - (k + d - 1)^2 = (k - 1)*(d - 1)^2 > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKExtendibility.robustness_max_entangled_and_submultiplicativity` from `src/lean/QuantumKExtendibility.lean` (`ARR-2026-22A49K073S94EVV0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separat", AIRR.SCIENCE record ARR-2026-22A49K073S94EVV0, https://airr.science/papers/ARR-2026-22A49K073S94EVV0/ — src/lean/QuantumKExtendibility.lean#L272-L304

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem QuantumKExtendibility.robustness_max_entangled_and_submultiplicativity (d k : Int) (hd : 2 ≤ d) (hk : 2 ≤ k) :
    k * d < k * (k + d - 1) ∧
    (k + d - 1) * (k + d - 1) < k * (k + d * d - 1) := by sorry
