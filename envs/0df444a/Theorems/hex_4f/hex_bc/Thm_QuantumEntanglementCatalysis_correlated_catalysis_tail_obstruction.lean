-- Prove2me | Theorems.hex_4f.hex_bc.Thm_QuantumEntanglementCatalysis_correlated_catalysis_tail_obstruction
-- name    : QuantumEntanglementCatalysis.correlated_catalysis_tail_obstruction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:28:53.343508+00:00
-- url     : https://prove2.me/theorems/4fbc63d3-8b8d-5c61-8ba4-a35f7449f023
-- title:
--   Correlated catalysis tail obstruction: Theorem 25 (Thm 5.1a): Cleared-denominator positivity and 2x classical-vs-quantum
-- statement:
--   Theorem 25 (Thm 5.1a): Cleared-denominator positivity and 2x classical-vs-quantum
--       doubling check for the tail-obstruction floor when p_d < q_d and c_k > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.correlated_catalysis_tail_obstruction` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L563-L572

theorem QuantumEntanglementCatalysis.correlated_catalysis_tail_obstruction (qd pd ck : Int)
    (htail : pd < qd) (hck : 0 < ck) :
    0 < 2 * (qd - pd) * ck ∧
    2 * (qd - pd) * ck < 4 * (qd - pd) * ck := by sorry
