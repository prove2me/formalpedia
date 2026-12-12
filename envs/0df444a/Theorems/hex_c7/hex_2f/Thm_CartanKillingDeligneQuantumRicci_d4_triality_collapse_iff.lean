-- Prove2me | Theorems.hex_c7.hex_2f.Thm_CartanKillingDeligneQuantumRicci_d4_triality_collapse_iff
-- name    : CartanKillingDeligneQuantumRicci.d4_triality_collapse_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:26:18.617472+00:00
-- url     : https://prove2.me/theorems/c72f561c-c474-5969-8148-91e94efe6c30
-- title:
--   D4 triality collapse iff: Theorem 7: Unique `D_4` triality merger — among all `n >= 4`, the orbital entries
-- statement:
--   Theorem 7: Unique `D_4` triality merger — among all `n >= 4`, the orbital entries
--   `T1 = T5` and `T2 = T3` coalesce, and the spectral pairs `(lambda_1, lambda_2)` and
--   `(lambda_3, lambda_4)` merge into triple degeneracies `1 + 2 = 3`, IF AND ONLY IF `n = 4`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingDeligneQuantumRicci.d4_triality_collapse_iff` from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L171-L192

theorem CartanKillingDeligneQuantumRicci.d4_triality_collapse_iff (n : Int) (hn : n ≥ 4) :
    (2 * (n - 3) = n - 2 ↔ n = 4) ∧
    (-(3 * n - 4) = -2 * (n - 2) * (n - 2) ↔ n = 4) ∧
    (2 * n - 1 = 6 * n - 17 ↔ n = 4) ∧
    (6 * n - 5 = 10 * n - 21 ↔ n = 4) := by sorry
