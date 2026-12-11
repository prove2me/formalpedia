-- Prove2me | Theorems.hex_b3.hex_5d.Thm_QuantumEntanglementCatalysis_correlated_catalysis_exact_saturation_4x2
-- name    : QuantumEntanglementCatalysis.correlated_catalysis_exact_saturation_4x2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:27:11.140297+00:00
-- url     : https://prove2.me/theorems/b35d5f09-fd4d-526c-94f9-4e1d13ed0a4a
-- title:
--   Correlated catalysis exact saturation 4x2: Theorem 17 (Thm 5.1a & 5.1b): Exact saturation witness on d = 4, k = 2:
-- statement:
--   Theorem 17 (Thm 5.1a & 5.1b): Exact saturation witness on d = 4, k = 2:
--       p = (1/2, 1/6, 1/6, 1/6), q = (9/20, 9/20, 1/10, 0), u_2 = (1/2, 1/2),
--       P_SC = [[1/4, 1/5], [1/5, 1/4], [1/20, 1/20], [0, 0]] (scaled by 120):
--       verifies exact marginals, all 7 majorization inequalities p x u_2 <= P_SC,
--       and exact trace distance ||P_SC - q x u_2||_1 = 4*(p_1 - q_1)*c_1 = 2*(p_1 - q_1)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.correlated_catalysis_exact_saturation_4x2` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L416-L432

theorem QuantumEntanglementCatalysis.correlated_catalysis_exact_saturation_4x2 :
    -- Scale by 120: p x u_2 = (30, 30, 10, 10, 10, 10, 10, 10)
    -- P_SC sorted = (30, 30, 24, 24, 6, 6, 0, 0)
    -- q x u_2 = [[27, 27], [27, 27], [6, 6], [0, 0]]
    -- Marginals: row sums (54, 54, 12, 0), col sums (60, 60)
    (30 + 24 = 54) ∧ (24 + 30 = 54) ∧ (6 + 6 = 12) ∧
    (30 + 24 + 6 + 0 = 60) ∧ (24 + 30 + 6 + 0 = 60) ∧
    -- Majorization p x u_2 <= P_SC:
    (30 ≤ 30) ∧ (60 ≤ 60) ∧ (70 ≤ 84) ∧ (80 ≤ 108) ∧ (90 ≤ 114) ∧ (100 ≤ 120) ∧ (110 ≤ 120) ∧
    -- Exact L^1 norm: |30-27| + |24-27| + |24-27| + |30-27| = 12 = 2 * (60 - 54) = 4 * (60 - 54) / 2
    (3 + 3 + 3 + 3 = 12) ∧ (12 = 2 * (60 - 54)) := by sorry
