-- Prove2me | Theorems.hex_a8.hex_88.Thm_QuantumEntanglementCatalysis_sharp_all_k_family_identities
-- name    : QuantumEntanglementCatalysis.sharp_all_k_family_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:27:41.230511+00:00
-- url     : https://prove2.me/theorems/a88829a3-9d66-56e5-97a4-0e30745c7c4e
-- title:
--   Sharp all k family identities: Theorem 4 (Thm 2.1b): Exact all-k >= 2 ordering and m = k^2 prefix-sum equality
-- statement:
--   Theorem 4 (Thm 2.1b): Exact all-k >= 2 ordering and m = k^2 prefix-sum equality
--       for the (k+2)-dimensional sharpness family p^{(k)}(t), q^{(k)}(t), c^{(k)}(t)
--       (t = a / b with 0 < k*a <= b): proves top-entry ordering p_1 <= q_1,
--       tail ordering p_k >= p_{k+1}, and the expanded cleared-denominator equality
--       S_{k^2}(p^{(k)}(t) x c^{(k)}(t)) = 1 - t^2 = S_{k^2}(q^{(k)}(t) x c^{(k)}(t)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.sharp_all_k_family_identities` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L136-L176

theorem QuantumEntanglementCatalysis.sharp_all_k_family_identities (k a b : Int)
    (hk : 2 ≤ k) (ha : 0 < a) (hka : k * a ≤ b) :
    -- Top-entry ordering p_1 = 1/k <= 1 - t = q_1 <=> k*a <= (k - 1)*b
    k * a ≤ (k - 1) * b ∧
    -- Entry p_k = 1/k - t^2 >= t^2/2 = p_{k+1} <=> 3*k*a^2 <= 2*b^2
    3 * k * (a * a) ≤ 2 * (b * b) ∧
    -- Expanded m = k^2 prefix sums (scaled by k*b^2):
    -- S_{k^2}(p x c) = (k-1)*b^2 + (b^2 - k*a^2)
    -- S_{k^2}(q x c) = k*(b-a)^2 + k*(b-a)*a + k*a*(b-a)
    ((k - 1) * (b * b) + (b * b - k * (a * a))
      = k * (b - a) * (b - a) + k * (b - a) * a + k * a * (b - a)) ∧
    -- Common value equals k*(b^2 - a^2):
    (k * (b - a) * (b - a) + k * (b - a) * a + k * a * (b - a)
      = k * (b * b - a * a)) := by sorry
