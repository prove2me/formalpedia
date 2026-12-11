-- Prove2me | Theorems.hex_4f.hex_df.Thm_QuantumKExtendibility_u1_bose_collapse_coherence_dominance
-- name    : QuantumKExtendibility.u1_bose_collapse_coherence_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:26:10.111258+00:00
-- url     : https://prove2.me/theorems/4fdfd1ad-da5b-589a-b2ad-808a1a1c6212
-- title:
--   U1 bose collapse coherence dominance: Exact SU(2) Wigner-Eckart Bose-collapse dominance (Lemma 4.1):
-- statement:
--   Exact SU(2) Wigner-Eckart Bose-collapse dominance (Lemma 4.1):
--       For every k >= 1, irrep index r >= 0, and charge q with r <= q and q + 1 + r <= k,
--       the off-diagonal coherence factor squared (q + 1 - r)*(k - r - q) is maximized uniquely at r = 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKExtendibility.u1_bose_collapse_coherence_dominance` from `src/lean/QuantumKExtendibility.lean` (`ARR-2026-22A49K073S94EVV0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separat", AIRR.SCIENCE record ARR-2026-22A49K073S94EVV0, https://airr.science/papers/ARR-2026-22A49K073S94EVV0/ — src/lean/QuantumKExtendibility.lean#L324-L332

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem QuantumKExtendibility.u1_bose_collapse_coherence_dominance
    (k r q : Nat) (hrq : r ≤ q) (hbound : q + 1 + r ≤ k) :
    (q + 1 - r) * (k - r - q) ≤ (q + 1) * (k - q) := by sorry
