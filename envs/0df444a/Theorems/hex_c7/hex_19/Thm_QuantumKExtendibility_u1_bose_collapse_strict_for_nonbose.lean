-- Prove2me | Theorems.hex_c7.hex_19.Thm_QuantumKExtendibility_u1_bose_collapse_strict_for_nonbose
-- name    : QuantumKExtendibility.u1_bose_collapse_strict_for_nonbose
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:26:15.950702+00:00
-- url     : https://prove2.me/theorems/c719278a-3dc3-5e66-bca7-ae82c8a901be
-- title:
--   U1 bose collapse strict for nonbose: Strict Bose-collapse dominance whenever r >= 1 (strictly weaker coherence in non-Bose irreps)
-- statement:
--   Strict Bose-collapse dominance whenever r >= 1 (strictly weaker coherence in non-Bose irreps).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKExtendibility.u1_bose_collapse_strict_for_nonbose` from `src/lean/QuantumKExtendibility.lean` (`ARR-2026-22A49K073S94EVV0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separat", AIRR.SCIENCE record ARR-2026-22A49K073S94EVV0, https://airr.science/papers/ARR-2026-22A49K073S94EVV0/ — src/lean/QuantumKExtendibility.lean#L334-L343

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem QuantumKExtendibility.u1_bose_collapse_strict_for_nonbose
    (k r q : Nat) (hr : 1 ≤ r) (hrq : r ≤ q) (hbound : q + 1 + r ≤ k) :
    (q + 1 - r) * (k - r - q) < (q + 1) * (k - q) := by sorry
