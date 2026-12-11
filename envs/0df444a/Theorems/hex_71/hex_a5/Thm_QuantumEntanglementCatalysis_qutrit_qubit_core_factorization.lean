-- Prove2me | Theorems.hex_71.hex_a5.Thm_QuantumEntanglementCatalysis_qutrit_qubit_core_factorization
-- name    : QuantumEntanglementCatalysis.qutrit_qubit_core_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:27:47.663731+00:00
-- url     : https://prove2.me/theorems/71a55c86-9b78-517d-addb-87be001f0df3
-- title:
--   Qutrit qubit core factorization: Theorem 6 (Thm 3.1a): Core non-negativity lemma for the global qutrit-qubit
-- statement:
--   Theorem 6 (Thm 3.1a): Core non-negativity lemma for the global qutrit-qubit
--       envelope: for any D > 0, U >= 0, and 0 < S <= 2*D - U (in particular for
--       u = U / D in [0, 1/2] and s = S / D in (0, 2 - u]), the exact cross-multiplied
--       difference (2*D + S)*(2*D - U)*(S + U) - 2*S*D*(2*D - U + S)
--       equals U * (2*D*(2*D - U) + S*(2*D - U - S)) >= 0 (strictly positive for U > 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.qutrit_qubit_core_factorization` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L202-L220

theorem QuantumEntanglementCatalysis.qutrit_qubit_core_factorization (D U S : Int)
    (hD : 0 < D) (hU0 : 0 ≤ U) (hS0 : 0 < S) (hSmax : S ≤ 2 * D - U) :
    (2 * D + S) * (2 * D - U) * (S + U) - 2 * S * D * (2 * D - U + S)
      = U * (2 * D * (2 * D - U) + S * (2 * D - U - S)) ∧
    0 ≤ (2 * D + S) * (2 * D - U) * (S + U) - 2 * S * D * (2 * D - U + S) := by sorry
