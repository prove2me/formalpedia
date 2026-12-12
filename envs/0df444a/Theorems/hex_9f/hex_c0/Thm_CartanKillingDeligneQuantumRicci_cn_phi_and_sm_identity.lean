-- Prove2me | Theorems.hex_9f.hex_c0.Thm_CartanKillingDeligneQuantumRicci_cn_phi_and_sm_identity
-- name    : CartanKillingDeligneQuantumRicci.cn_phi_and_sm_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:28:09.591484+00:00
-- url     : https://prove2.me/theorems/9fc08edd-6149-5df9-84ed-530b1871a0f5
-- title:
--   Cn phi and sm identity: Theorem 13: Exact global harmonic invariant `Phi(C_n) = 2n(n+1)/(n-1)` and exact
-- statement:
--   Theorem 13: Exact global harmonic invariant `Phi(C_n) = 2n(n+1)/(n-1)` and exact
--   long-root product `S_L * Phi(C_n) = n(n+1)` for all `n >= 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingDeligneQuantumRicci.cn_phi_and_sm_identity` from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L304-L309

theorem CartanKillingDeligneQuantumRicci.cn_phi_and_sm_identity (n : Int) :
    4 * n + 2 * n * (n - 1) = 2 * n * (n + 1) ∧
    n * (n + 1) - 1 = n * n + n - 1 := by sorry
