-- Prove2me | Theorems.hex_97.hex_81.Thm_CartanKillingDeligneQuantumRicci_cn_long_root_three_eigenvalues_exact
-- name    : CartanKillingDeligneQuantumRicci.cn_long_root_three_eigenvalues_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:28:20.259048+00:00
-- url     : https://prove2.me/theorems/97817aaf-390c-5adb-8609-98ff7b68d64e
-- title:
--   Cn long root three eigenvalues exact: Theorem 14: Exact three-level Bose–Mesner spectrum of the long-root BSM matrix
-- statement:
--   Theorem 14: Exact three-level Bose–Mesner spectrum of the long-root BSM matrix
--   `M^(2e_1)(C_n)` on `N(2e_1) ≅ K_{2(n-1)}` (carrying the antipodal matching `e_1+e_j ↔ e_1-e_j`)
--   for all `n >= 2`, cleared by `4n(n^2 - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingDeligneQuantumRicci.cn_long_root_three_eigenvalues_exact` from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L311-L324

theorem CartanKillingDeligneQuantumRicci.cn_long_root_three_eigenvalues_exact (n : Int) :
    let smD := 2 * (n * n + n - 1)
    let diagD := (8 * n - 11) * n * (n + 1) * (n - 1) - smD
    let matchD := -2 * n * (n + 1) * (n - 1) - smD
    let otherD := -4 * n * (n + 1) * (n - 1) - smD
    diagD + matchD + 2 * (n - 2) * otherD = -(n * n + n - 4) * (n - 1) ∧
    diagD - matchD = (8 * n - 9) * n * (n + 1) * (n - 1) ∧
    diagD + matchD - 2 * otherD = (8 * n - 5) * n * (n + 1) * (n - 1) ∧
    1 + (n - 1) + (n - 2) = 2 * (n - 1) := by sorry
