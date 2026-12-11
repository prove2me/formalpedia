-- Prove2me | Theorems.hex_b6.hex_8d.Thm_QuantumCoherenceGeometry_coherence_five_term_chain_strict_ordering
-- name    : QuantumCoherenceGeometry.coherence_five_term_chain_strict_ordering
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:21:30.603212+00:00
-- url     : https://prove2.me/theorems/b68d2522-9f7e-5393-83d9-b39b2309439e
-- title:
--   Coherence five term chain strict ordering: Theorem 9 (Thm 3.1a-b): Cleared-denominator chaining of the five-term
-- statement:
--   Theorem 9 (Thm 3.1a-b): Cleared-denominator chaining of the five-term
--       coherence hierarchy and strict separation on rho_perp for all d >= 3:
--       from c <= 2*(d-1)*fs, fs <= fm, fm <= ct, 2*ct <= c, deduces the full
--       cleared chain c <= 2*(d-1)*ct <= (d-1)*c, and certifies strict separation
--       1/(2*(d-1)) < 1/d < 1/2 on rho_perp (cleared: d < 2*(d-1) < d*(d-1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.coherence_five_term_chain_strict_ordering` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L191-L209

theorem QuantumCoherenceGeometry.coherence_five_term_chain_strict_ordering (d c fs fm ct : Int)
    (hd : 3 ≤ d) (h1 : c ≤ 2 * (d - 1) * fs) (h2 : fs ≤ fm)
    (h3 : fm ≤ ct) (h4 : 2 * ct ≤ c) :
    c ≤ 2 * (d - 1) * ct ∧
    2 * (d - 1) * ct ≤ (d - 1) * c ∧
    d < 2 * (d - 1) ∧
    2 * (d - 1) < d * (d - 1) := by sorry
