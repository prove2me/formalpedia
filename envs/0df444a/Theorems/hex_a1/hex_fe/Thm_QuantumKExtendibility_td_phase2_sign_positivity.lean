-- Prove2me | Theorems.hex_a1.hex_fe.Thm_QuantumKExtendibility_td_phase2_sign_positivity
-- name    : QuantumKExtendibility.td_phase2_sign_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:26:34.396251+00:00
-- url     : https://prove2.me/theorems/a1fec986-5cf8-5e8d-82b2-5cbabcca1560
-- title:
--   Td phase2 sign positivity: Exact sign certificate for Phase II primal=dual closure in Theorem 4.1:
-- statement:
--   Exact sign certificate for Phase II primal=dual closure in Theorem 4.1:
--       When k >= 2 and D < 2*k*R < (2*k + 1)*D (with D > 0), both factors in
--       2*target - (1 - N_v) = 2*R*(2*k*R - D)*(2*k*R - (2*k+1)*D) / ((2*k*R)*(2*k*R - (2*k+2)*D) - (2*k-1)*D^2)
--       have the exact same (negative) sign, so the ratio is strictly positive!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKExtendibility.td_phase2_sign_positivity` from `src/lean/QuantumKExtendibility.lean` (`ARR-2026-22A49K073S94EVV0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separat", AIRR.SCIENCE record ARR-2026-22A49K073S94EVV0, https://airr.science/papers/ARR-2026-22A49K073S94EVV0/ — src/lean/QuantumKExtendibility.lean#L442-L472

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem QuantumKExtendibility.td_phase2_sign_positivity (k R D : Int) (hk : 2 ≤ k) (hD : 0 < D)
    (hlo : D < 2 * k * R) (hhi : 2 * k * R < (2 * k + 1) * D) :
    (2 * k * R - D) * (2 * k * R - (2 * k + 1) * D) < 0 ∧
    (2 * k * R) * (2 * k * R - (2 * k + 2) * D) - (2 * k - 1) * (D * D) < 0 := by sorry
