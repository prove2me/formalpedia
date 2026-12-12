-- Prove2me | Theorems.hex_d9.hex_4b.Thm_CartanKillingDeligneQuantumRicci_bn_phi_and_2hop_identities
-- name    : CartanKillingDeligneQuantumRicci.bn_phi_and_2hop_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:28:35.298155+00:00
-- url     : https://prove2.me/theorems/d94b49db-ab8d-5e2e-841b-f12f7f4fb3cc
-- title:
--   Bn phi and 2hop identities: Theorem 16: Exact global harmonic invariant `Phi(B_n)` and 5-family non-neighbor
-- statement:
--   Theorem 16: Exact global harmonic invariant `Phi(B_n)` and 5-family non-neighbor
--   2-hop Schur sums for the long root `w = e_1 + e_2` in `B_n` (`n >= 3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingDeligneQuantumRicci.bn_phi_and_2hop_identities` from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L351-L360

theorem CartanKillingDeligneQuantumRicci.bn_phi_and_2hop_identities (n : Int) :
    2 * n * (2 * n - 3) + 4 * n * (n - 1) * (n - 1)
      = 2 * n * (2 * n * n - 2 * n - 1) ∧
    (2 + 2 * (n - 2)) * (2 * n - 3) + 2 = 4 * n * n - 10 * n + 8 ∧
    2 * (n - 2) * (2 * n - 3) + 4 * (n - 2) = 2 * (n - 2) * (2 * n - 1) ∧
    2 * (n - 2) * (4 * n - 9) * (2 * n - 3) + 8 * (n - 2) * (n - 2)
      = 2 * (n - 2) * (8 * n * n - 26 * n + 19) := by sorry
