-- Prove2me | Theorems.hex_bf.hex_86.Thm_CartanKillingDeligneQuantumRicci_cn_universal_strict_negativity
-- name    : CartanKillingDeligneQuantumRicci.cn_universal_strict_negativity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:30:53.868179+00:00
-- url     : https://prove2.me/theorems/bf867e4b-6f64-5aaf-a011-67c9f7389c9d
-- title:
--   Cn universal strict negativity: Theorem 15: Universal strict negativity and monotonicity of `C_n` for ALL `n >= 2`:
-- statement:
--   Theorem 15: Universal strict negativity and monotonicity of `C_n` for ALL `n >= 2`:
--   `-1/4 < -1/4 + 1/(n(n+1)) < 0`, strictly decreasing in `n`, and strictly below all
--   excited long-root eigenvalues and `kappa_{1x1}(C_n) = (4n - 5)/4`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingDeligneQuantumRicci.cn_universal_strict_negativity` from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L326-L347

theorem CartanKillingDeligneQuantumRicci.cn_universal_strict_negativity (n : Int) (hn : n ≥ 2) :
    -(n * n + n - 4) < 0 ∧
    -n * (n + 1) < -(n * n + n - 4) ∧
    n * (n + 1) < (n + 1) * (n + 2) ∧
    -(n * n + n - 4) < (4 * n - 5) * n * (n + 1) ∧
    4 * n - 5 < 8 * n - 9 := by sorry
