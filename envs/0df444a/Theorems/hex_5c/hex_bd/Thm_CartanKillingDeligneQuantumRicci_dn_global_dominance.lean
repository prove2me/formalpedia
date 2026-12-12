-- Prove2me | Theorems.hex_5c.hex_bd.Thm_CartanKillingDeligneQuantumRicci_dn_global_dominance
-- name    : CartanKillingDeligneQuantumRicci.dn_global_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:30:01.434507+00:00
-- url     : https://prove2.me/theorems/5cbd7c42-954f-56d7-84db-7ce66d0b9f65
-- title:
--   Dn global dominance: Theorem 6: Global dominance of `lambda_0(D_n) = (2n - 5)/4 + 1/(2n(n-1))` over all
-- statement:
--   Theorem 6: Global dominance of `lambda_0(D_n) = (2n - 5)/4 + 1/(2n(n-1))` over all
--   five excited eigenvalues and over `kappa_{1x1}(D_n) = (10n - 21)/4` for every `n >= 4`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingDeligneQuantumRicci.dn_global_dominance` from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L139-L169

theorem CartanKillingDeligneQuantumRicci.dn_global_dominance (n : Int) (hn : n ≥ 4) :
    let V := 2 * n * (n - 1)
    (2 * n - 5) * V + 4 < (2 * n - 1) * V ∧
    (2 * n - 5) * V + 4 < (6 * n - 17) * V ∧
    (6 * n - 17) * V < (6 * n - 5) * V ∧
    (6 * n - 5) * V ≤ (10 * n - 21) * V ∧
    (10 * n - 21) * V < (10 * n - 13) * V ∧
    (2 * n - 5) * V + 4 < (10 * n - 21) * V := by sorry
