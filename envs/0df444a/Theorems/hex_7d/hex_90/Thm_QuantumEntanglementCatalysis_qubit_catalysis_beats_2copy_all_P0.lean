-- Prove2me | Theorems.hex_7d.hex_90.Thm_QuantumEntanglementCatalysis_qubit_catalysis_beats_2copy_all_P0
-- name    : QuantumEntanglementCatalysis.qubit_catalysis_beats_2copy_all_P0
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:28:47.728633+00:00
-- url     : https://prove2.me/theorems/7d9041ea-faa1-5fb2-b5df-3feec4a78e24
-- title:
--   Qubit catalysis beats 2copy all P0: Theorem 22 (Thm 6.1b): Strict hierarchy of qubit catalysis over 2-copy
-- statement:
--   Theorem 22 (Thm 6.1b): Strict hierarchy of qubit catalysis over 2-copy
--       probabilistic conversion in d = 3 for EVERY P_0 = a / b in (0, 1):
--       (P_0 + sqrt(16*P_0 - 7*P_0^2))/4 > (4*P_0 - P_0^2)/3
--       <=> 9*(16*P_0 - 7*P_0^2) - (13*P_0 - 4*P_0^2)^2
--         = 8*P_0*(1 - P_0)*(18 - 11*P_0 + 2*P_0^2) > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.qubit_catalysis_beats_2copy_all_P0` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L498-L523

theorem QuantumEntanglementCatalysis.qubit_catalysis_beats_2copy_all_P0 (a b : Int)
    (ha : 0 < a) (hlt : a < b) :
    9 * (16 * a * b - 7 * a * a) * (b * b) - (13 * a * b - 4 * a * a) * (13 * a * b - 4 * a * a)
      = 8 * a * (b - a) * (18 * b * b - 11 * a * b + 2 * a * a) ∧
    0 < 18 * b * b - 11 * a * b + 2 * a * a ∧
    (13 * a * b - 4 * a * a) * (13 * a * b - 4 * a * a)
      < 9 * (16 * a * b - 7 * a * a) * (b * b) := by sorry
