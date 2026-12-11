-- Prove2me | Theorems.hex_5f.hex_8a.Thm_QuantumKExtendibility_werner_bose_gap_peak_at_d_minus_1
-- name    : QuantumKExtendibility.werner_bose_gap_peak_at_d_minus_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:26:45.469012+00:00
-- url     : https://prove2.me/theorems/5f8a7887-62d1-5f3f-8bb7-c634c18bb5ab
-- title:
--   Werner bose gap peak at d minus 1: Exact global maximum of the Bose-vs-general gap (min(k, d - 1) - 1) / (2k) over all k >= 1
-- statement:
--   Exact global maximum of the Bose-vs-general gap (min(k, d - 1) - 1) / (2k) over all k >= 1
--       is attained at k = d - 1, equaling (d - 2) / (2*(d - 1)):
--       cleared as (d - 1) * (min(k, d - 1) - 1) <= k * (d - 2) for all d >= 3, k >= 1!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKExtendibility.werner_bose_gap_peak_at_d_minus_1` from `src/lean/QuantumKExtendibility.lean` (`ARR-2026-22A49K073S94EVV0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separat", AIRR.SCIENCE record ARR-2026-22A49K073S94EVV0, https://airr.science/papers/ARR-2026-22A49K073S94EVV0/ — src/lean/QuantumKExtendibility.lean#L485-L508

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem QuantumKExtendibility.werner_bose_gap_peak_at_d_minus_1 (d k : Nat) (hd : 3 ≤ d) (hk : 1 ≤ k) :
    (d - 1) * (Nat.min k (d - 1) - 1) ≤ k * (d - 2) := by sorry
