-- Prove2me | Theorems.hex_51.hex_62.Thm_CartanKillingDeligneQuantumRicci_f4_exact_quadratic_bracket
-- name    : CartanKillingDeligneQuantumRicci.f4_exact_quadratic_bracket
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:29:25.706521+00:00
-- url     : https://prove2.me/theorems/516273fe-15fb-5de4-b198-036ab6ad76d1
-- title:
--   F4 exact quadratic bracket: Theorem 20: Exact quadratic minimal polynomial localization for `F_4`:
-- statement:
--   Theorem 20: Exact quadratic minimal polynomial localization for `F_4`:
--   `P_{F_4}(x) = 5355 x^2 - 50022 x + 51692` has discriminant `4 * 348739461 > 0`, both
--   roots strictly positive, and its smaller root `(25011 - sqrt(348739461))/5355` lies
--   strictly in `(11832/10000, 11833/10000)`, strictly exceeding `kappa(D_4) = 19/24`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingDeligneQuantumRicci.f4_exact_quadratic_bracket` from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L487-L498

theorem CartanKillingDeligneQuantumRicci.f4_exact_quadratic_bracket :
    let P (p q : Int) := 5355 * p * p - 50022 * p * q + 51692 * q * q
    25011 * 25011 - 5355 * 51692 = 348739461 ∧
    P 11832 10000 > 0 ∧
    P 11833 10000 < 0 ∧
    11833 * 5355 < 25011 * 10000 ∧
    19 * 10000 < 11832 * 24 := by sorry
