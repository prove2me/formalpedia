-- Prove2me | Theorems.hex_4a.hex_a4.Thm_CartanKillingDeligneQuantumRicci_an_four_eigenvalues_exact
-- name    : CartanKillingDeligneQuantumRicci.an_four_eigenvalues_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:25:44.06513+00:00
-- url     : https://prove2.me/theorems/4aa4409c-5729-5ea6-ad3b-9579e726795f
-- title:
--   An four eigenvalues exact: Theorem 2: All four exact eigenvalues of `M^(e_1 - e_2)(A_n)` for all `n >= 2`
-- statement:
--   Theorem 2: All four exact eigenvalues of `M^(e_1 - e_2)(A_n)` for all `n >= 2`
--   derived directly from its four orbital entries (`diag`, `same`, `opp_match`, `opp_unmatch`),
--   cleared by the common denominator `4 * n * (n + 1) * (n - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingDeligneQuantumRicci.an_four_eigenvalues_exact` from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L55-L78

theorem CartanKillingDeligneQuantumRicci.an_four_eigenvalues_exact (n : Int) :
    let V := n * (n + 1)
    let smD := 2 * (V - 1)
    let diagD := (3 * n - 4) * V * (n - 1) - smD
    let sameD := -2 * V * (n - 1) - smD
    let oppMD := 2 * V * (n - 1) - smD
    let oppUD := -smD
    -- 1. Even constant mode 1 (mult 1): lambda_even = (n - 2)/4 + 1/(n(n+1))
    diagD + (n - 2) * sameD + oppMD + (n - 2) * oppUD
      = ((n - 2) * V + 4) * (n - 1) ∧
    -- 2. Odd clique-difference mode 1_{P1} - 1_{P2} (mult 1): lambda_odd = (n - 2)/4
    diagD + (n - 2) * sameD - oppMD - (n - 2) * oppUD
      = (n - 2) * V * (n - 1) ∧
    -- 3. Symmetric orthogonal modes (v, +v) (mult n - 2): lambda_+ = 3n/4
    diagD - sameD + oppMD - oppUD = 3 * n * V * (n - 1) ∧
    -- 4. Antisymmetric orthogonal modes (v, -v) (mult n - 2): lambda_- = (3n - 4)/4
    diagD - sameD - oppMD + oppUD = (3 * n - 4) * V * (n - 1) ∧
    -- 5. Exact multiplicity sum = r = 2(n - 1)
    1 + 1 + (n - 2) + (n - 2) = 2 * (n - 1) := by sorry
