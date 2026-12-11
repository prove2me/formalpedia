-- Prove2me | Theorems.hex_90.hex_f2.Thm_QuantumEntanglementCatalysis_multicopy_3copy_nonmonotonicity_below_P0
-- name    : QuantumEntanglementCatalysis.multicopy_3copy_nonmonotonicity_below_P0
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:28:41.962311+00:00
-- url     : https://prove2.me/theorems/90f26912-4563-533d-871e-e5ae80c08deb
-- title:
--   Multicopy 3copy nonmonotonicity below P0: Theorem 21 (Thm 6.1a): Exact 3-copy non-monotonicity on d = 3:
-- statement:
--   Theorem 21 (Thm 6.1a): Exact 3-copy non-monotonicity on d = 3:
--       for p = (1 - eps, eps/2, eps/2), q = (1/2, 1/2, 0) (eps = a/b, P_0 = 2*eps),
--       P_max(p^{\otimes 3} -> q^{\otimes 3}) = 8*(3*eps^2 - 2*eps^3) drops strictly below
--       P_0 = 2*eps whenever 8*eps^2 - 12*eps + 1 > 0 (in particular for all 12*a <= b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.multicopy_3copy_nonmonotonicity_below_P0` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L480-L496

theorem QuantumEntanglementCatalysis.multicopy_3copy_nonmonotonicity_below_P0 (a b : Int)
    (ha : 0 < a) (h12 : 12 * a ≤ b) :
    (2 * a * b * b) - 8 * (3 * a * a * b - 2 * a * a * a)
      = 2 * a * (b * b - 12 * a * b + 8 * a * a) ∧
    8 * (3 * a * a * b - 2 * a * a * a) < 2 * a * b * b := by sorry
