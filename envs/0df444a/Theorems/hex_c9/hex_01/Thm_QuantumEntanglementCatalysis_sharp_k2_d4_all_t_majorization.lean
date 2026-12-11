-- Prove2me | Theorems.hex_c9.hex_01.Thm_QuantumEntanglementCatalysis_sharp_k2_d4_all_t_majorization
-- name    : QuantumEntanglementCatalysis.sharp_k2_d4_all_t_majorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:27:35.460895+00:00
-- url     : https://prove2.me/theorems/c9018897-6c4a-56c0-a11e-f1327f8e9a9d
-- title:
--   Sharp k2 d4 all t majorization: Theorem 3 (Thm 2.1b): Exact all-t in (0, 1/2] deterministic qubit-catalysis
-- statement:
--   Theorem 3 (Thm 2.1b): Exact all-t in (0, 1/2] deterministic qubit-catalysis
--       sharpness at k = 2, d = 4 (t = a / b with 0 < 2*a <= b):
--       scaling all 8 entries of p(t) x c(t) and q(t) x c(t) by 2*b^3, verifies
--       ALL seven prefix-sum majorization inequalities S_m(p x c) <= S_m(q x c) for
--       m = 1..7 (including BOTH branches of m = 2 and genuine expanded 4-term
--       equality at m = 4) directly from the literal tensor entries, plus normalization.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.sharp_k2_d4_all_t_majorization` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L75-L134

theorem QuantumEntanglementCatalysis.sharp_k2_d4_all_t_majorization (a b : Int) (ha : 0 < a) (hb : 2 * a ≤ b) :
    let u1 := b * b * (b - a)
    let u2 := (b * b - 2 * a * a) * (b - a)
    let u3 := b * b * a
    let u4 := (b * b - 2 * a * a) * a
    let u5 := a * a * (b - a)
    let u7 := a * a * a
    let v1 := 2 * b * (b - a) * (b - a)
    let v2 := 2 * b * a * (b - a)
    let v3 := b * a * (b - a)
    let v5 := b * a * a
    -- Normalization of both tensor spectra to 2*b^3:
    (u1 + u2 + u3 + u4 + u5 + u5 + u7 + u7 = 2 * b * b * b) ∧
    (v1 + v2 + v3 + v3 + v5 + v5 = 2 * b * b * b) ∧
    -- m = 1:
    u1 ≤ v1 ∧
    -- m = 2 (both ordering branches u2 >= u3 and u3 >= u2):
    u1 + u2 ≤ v1 + v2 ∧
    u1 + u3 ≤ v1 + v2 ∧
    -- m = 3:
    u1 + u2 + u3 ≤ v1 + v2 + v3 ∧
    -- m = 4 (genuine expanded 4-term equality S_4(p x c) = S_4(q x c)):
    u1 + u2 + u3 + u4 = v1 + v2 + v3 + v3 ∧
    -- m = 5, 6, 7:
    u1 + u2 + u3 + u4 + u5 ≤ v1 + v2 + v3 + v3 + v5 ∧
    u1 + u2 + u3 + u4 + u5 + u5 ≤ v1 + v2 + v3 + v3 + v5 + v5 ∧
    u1 + u2 + u3 + u4 + u5 + u5 + u7 ≤ v1 + v2 + v3 + v3 + v5 + v5 := by sorry
