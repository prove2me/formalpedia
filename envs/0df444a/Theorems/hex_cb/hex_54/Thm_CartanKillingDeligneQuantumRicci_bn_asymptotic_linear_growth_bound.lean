-- Prove2me | Theorems.hex_cb.hex_54.Thm_CartanKillingDeligneQuantumRicci_bn_asymptotic_linear_growth_bound
-- name    : CartanKillingDeligneQuantumRicci.bn_asymptotic_linear_growth_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:31:15.093396+00:00
-- url     : https://prove2.me/theorems/cb54da22-ec58-595e-b94d-741c6660c86a
-- title:
--   Bn asymptotic linear growth bound: Theorem 18: Sharp all-`n` linear-growth localization for `B_n` (`n >= 3`):
-- statement:
--   Theorem 18: Sharp all-`n` linear-growth localization for `B_n` (`n >= 3`):
--   evaluating the cleared characteristic polynomial `P_B(x) = 8*n*(2n-3)*(2n^2-2n-1)*x^2
--   - 2*(2n-3)*trN*x + detN` proves `P_B((n-3)/2) > 0`, `P_B((n-2)/2) < 0`, and
--   `(n-3)/2 < tr(Q)/2`, trapping `lambda_min(Q(B_n)) ∈ ((n-3)/2, (n-2)/2)` for EVERY `n >= 3`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingDeligneQuantumRicci.bn_asymptotic_linear_growth_bound` from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L428-L473

theorem CartanKillingDeligneQuantumRicci.bn_asymptotic_linear_growth_bound (n : Int) (hn : n ≥ 3) :
    let n2 := n * n
    let n3 := n2 * n
    let n4 := n2 * n2
    let n5 := n4 * n
    let P := 2 * n2 - 2 * n - 1
    let A := 8 * n * (2 * n - 3) * P
    let B := 2 * (2 * n - 3) * (16 * n4 - 30 * n3 + 6 * n2 + 11 * n - 4)
    let C := (n - 1) * (24 * n5 - 96 * n4 + 98 * n3 + 22 * n2 - 67 * n + 20)
    A * ((n - 3) * (n - 3)) - 2 * B * (n - 3) + 4 * C > 0 ∧
    A * ((n - 2) * (n - 2)) - 2 * B * (n - 2) + 4 * C < 0 ∧
    A * (n - 3) < B := by sorry
