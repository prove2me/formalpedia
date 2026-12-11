-- Prove2me | Theorems.hex_84.hex_49.Thm_QuantumCoherenceGeometry_robustness_l1_chain_from_fmio
-- name    : QuantumCoherenceGeometry.robustness_l1_chain_from_fmio
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:21:48.224018+00:00
-- url     : https://prove2.me/theorems/8449096d-1067-576c-b665-b1525b38c08f
-- title:
--   Robustness l1 chain from fmio: Theorem 12 (Thm 3.1a): Cleared-denominator derivation of the Piani/Napoli
-- statement:
--   Theorem 12 (Thm 3.1a): Cleared-denominator derivation of the Piani/Napoli
--       lower bound C_{l1}/(d - 1) <= C_R directly from the five-term chain
--       (c <= 2*(d - 1)*f and 2*f <= r => c <= (d - 1)*r) and strict separation of
--       endpoints for every d >= 3, r > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.robustness_l1_chain_from_fmio` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L241-L254

theorem QuantumCoherenceGeometry.robustness_l1_chain_from_fmio (d c f r : Int)
    (hd : 3 ≤ d) (hr : 0 < r) (hchain : c ≤ 2 * (d - 1) * f) (hrob : 2 * f ≤ r) :
    c ≤ (d - 1) * r ∧
    r < (d - 1) * r ∧
    (d - 1) * r - r = (d - 2) * r := by sorry
