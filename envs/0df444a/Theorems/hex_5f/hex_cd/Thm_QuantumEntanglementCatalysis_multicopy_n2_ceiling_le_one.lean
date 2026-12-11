-- Prove2me | Theorems.hex_5f.hex_cd.Thm_QuantumEntanglementCatalysis_multicopy_n2_ceiling_le_one
-- name    : QuantumEntanglementCatalysis.multicopy_n2_ceiling_le_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:27:17.464256+00:00
-- url     : https://prove2.me/theorems/5fcd151d-ffc5-5cb0-9d16-d0800a80b952
-- title:
--   Multicopy n2 ceiling le one: Theorem 23 (Thm 6.1a): Exact monotonicity of the general n-copy ceiling
-- statement:
--   Theorem 23 (Thm 6.1a): Exact monotonicity of the general n-copy ceiling
--       ratio at n = 2: 2*r*P_0 - (r-1)*P_0^2 < 2*r*P_0 and strict upper bound
--       (2*r*P_0 - (r-1)*P_0^2)/(r+1) <= 1 for every r >= 2 and 0 < P_0 <= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.multicopy_n2_ceiling_le_one` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L525-L541

theorem QuantumEntanglementCatalysis.multicopy_n2_ceiling_le_one (r a b : Int)
    (hr : 2 ≤ r) (ha : 0 < a) (hab : a ≤ b) :
    (r + 1) * (b * b) - (2 * r * a * b - (r - 1) * (a * a))
      = (b - a) * ((r + 1) * b - (r - 1) * a) ∧
    2 * r * a * b - (r - 1) * (a * a) ≤ (r + 1) * (b * b) := by sorry
