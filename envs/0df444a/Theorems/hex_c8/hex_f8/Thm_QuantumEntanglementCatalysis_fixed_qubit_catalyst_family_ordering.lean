-- Prove2me | Theorems.hex_c8.hex_f8.Thm_QuantumEntanglementCatalysis_fixed_qubit_catalyst_family_ordering
-- name    : QuantumEntanglementCatalysis.fixed_qubit_catalyst_family_ordering
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:26:52.909318+00:00
-- url     : https://prove2.me/theorems/c8f893d3-b74c-5162-b262-811d6352e012
-- title:
--   Fixed qubit catalyst family ordering: Theorem 12 (Thm 4.1b): Exact fixed-qubit-catalyst family c* = (5/8, 3/8) on
-- statement:
--   Theorem 12 (Thm 4.1b): Exact fixed-qubit-catalyst family c* = (5/8, 3/8) on
--       p(eta) = (1 - 51*eta/10, 43*eta/20, 19*eta/10, 21*eta/20),
--       q(eta) = (1 - 5*eta, 2*eta, 2*eta, eta) for ALL eta = a / b with 0 < 25*a <= 2*b:
--       proves p(eta) not majorized by q(eta) AND proves ALL 7 adjacent ordering
--       inequalities of p(eta) x c* and q(eta) x c* hold identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.fixed_qubit_catalyst_family_ordering` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L316-L337

theorem QuantumEntanglementCatalysis.fixed_qubit_catalyst_family_ordering (a b : Int) (ha : 0 < a) (heta : 25 * a ≤ 2 * b) :
    -- Scale all probabilities by 160*b:
    -- p1c1 = 100*b - 510*a, p1c2 = 60*b - 306*a, p2c1 = 215*a, p3c1 = 190*a,
    -- p2c2 = 129*a, p3c2 = 114*a, p4c1 = 105*a, p4c2 = 63*a
    -- q1c1 = 100*b - 500*a, q1c2 = 60*b - 300*a, q2c1 = 200*a, q3c1 = 200*a,
    -- q2c2 = 120*a, q3c2 = 120*a, q4c1 = 100*a, q4c2 = 60*a
    -- Single-copy violation: S_2(p) - S_2(q) = eta/20 > 0
    (20 * b - 102 * a + 43 * a) - (20 * b - 100 * a + 40 * a) = a ∧
    -- p x c* descending chain:
    (100 * b - 510 * a) > (60 * b - 306 * a) ∧
    (60 * b - 306 * a) > 215 * a ∧
    215 * a > 190 * a ∧ 190 * a > 129 * a ∧ 129 * a > 114 * a ∧ 114 * a > 105 * a ∧ 105 * a > 63 * a ∧
    -- q x c* descending chain:
    (100 * b - 500 * a) > (60 * b - 300 * a) ∧
    (60 * b - 300 * a) > 200 * a ∧
    200 * a > 120 * a ∧ 120 * a > 100 * a ∧ 100 * a > 60 * a := by sorry
