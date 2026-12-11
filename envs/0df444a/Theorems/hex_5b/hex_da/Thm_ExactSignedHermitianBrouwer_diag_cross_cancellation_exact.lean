-- Prove2me | Theorems.hex_5b.hex_da.Thm_ExactSignedHermitianBrouwer_diag_cross_cancellation_exact
-- name    : ExactSignedHermitianBrouwer.diag_cross_cancellation_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:03:40.176268+00:00
-- url     : https://prove2.me/theorems/5bdaad3c-14be-5668-8a84-f719a5d6847b
-- title:
--   Diag cross cancellation exact: Exact cleared-denominator identity underlying the Diagonal-Cross-Block
-- statement:
--   Exact cleared-denominator identity underlying the Diagonal-Cross-Block
--       Cancellation Lemma (Lemma 2.1): for any `a, k, Rp, Rm : Int` with
--       `a = k + Rp - Rm`,
--         `a(a - 1) - 2(a - 1) Rp + 2 a Rm = k(k - 1) + (Rp + Rm) - (Rp + Rm)^2 + 4 Rp Rm`.
--       Dividing by `2` gives
--         `C(a, 2) - (a - 1) Rp + a Rm = C(k, 2) + (R - R^2)/2 + 2 Rp Rm`,
--       and subtracting `sum min(q_u, p_v)` yields
--         `Phi_diag(P) = C(k, 2) + (R - R^2)/2 - sum_{V+ x V-} (min(q_u, p_v) - 2 q_u p_v)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExactSignedHermitianBrouwer.diag_cross_cancellation_exact` from `src/lean/ExactSignedHermitianBrouwerCore.lean` (`ARR-2026-5KKKR2GY2E9MZT2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Signed and Hermitian Brouwer Constant 3/2^(7/3)", AIRR.SCIENCE record ARR-2026-5KKKR2GY2E9MZT2S, https://airr.science/papers/ARR-2026-5KKKR2GY2E9MZT2S/ (DOI: 10.5281/zenodo.24731141) — src/lean/ExactSignedHermitianBrouwerCore.lean#L22-L70

theorem ExactSignedHermitianBrouwer.diag_cross_cancellation_exact (a k Rp Rm : Int) (ha : a = k + Rp - Rm) :
    a * (a - 1) - 2 * (a - 1) * Rp + 2 * a * Rm =
      k * (k - 1) + (Rp + Rm) - (Rp + Rm) * (Rp + Rm) + 4 * Rp * Rm := by sorry
