-- Prove2me | Theorems.hex_7b.hex_8c.Thm_QuantumKExtendibility_werner_bose_gap_strictness
-- name    : QuantumKExtendibility.werner_bose_gap_strictness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:26:40.272219+00:00
-- url     : https://prove2.me/theorems/7b8cb3e3-0ed6-5009-9764-457fcc321e11
-- title:
--   Werner bose gap strictness: Exact Bose-vs-general Werner gap monotonicity and strictness (Theorem 5.1):
-- statement:
--   Exact Bose-vs-general Werner gap monotonicity and strictness (Theorem 5.1):
--       min(k, d - 1) >= 1 for all d >= 2, k >= 1, and min(k, d - 1) > 1 iff d >= 3 and k >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKExtendibility.werner_bose_gap_strictness` from `src/lean/QuantumKExtendibility.lean` (`ARR-2026-22A49K073S94EVV0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separat", AIRR.SCIENCE record ARR-2026-22A49K073S94EVV0, https://airr.science/papers/ARR-2026-22A49K073S94EVV0/ — src/lean/QuantumKExtendibility.lean#L476-L483

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem QuantumKExtendibility.werner_bose_gap_strictness (d k : Nat) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    1 ≤ min k (d - 1) ∧
    (1 < min k (d - 1) ↔ (3 ≤ d ∧ 2 ≤ k)) := by sorry
