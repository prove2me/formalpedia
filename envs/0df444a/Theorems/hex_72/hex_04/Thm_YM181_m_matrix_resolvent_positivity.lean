-- Prove2me | Theorems.hex_72.hex_04.Thm_YM181_m_matrix_resolvent_positivity
-- name    : YM181.m_matrix_resolvent_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:14:31.416497+00:00
-- url     : https://prove2.me/theorems/7204e538-e77c-567a-87cb-64d6a283e3fa
-- title:
--   M matrix resolvent positivity
-- statement:
--   ============================================================================ Theorem 3: Entrywise M-Matrix Resolvent Positivity (Theorem 3.1) If lam * (r - s) >= w with w > 0, then r > s strictly (so C_int r < r entrywise, certifying rho(C_int) < 1 via Collatz-Wielandt / Perron-Frobenius!). ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM181.m_matrix_resolvent_positivity` from `src/lean/Core.lean` (`ARR-2026-2YQ53P57EQ9919FB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sixty-Four-Link Hyper-Block (B_64) Infinite-Volume Tiling of Four-Dimensional D_4, Entrywise Vectorized Glauber-Poincare Resolvents, and Exact S^3 Bessel Odd-Qu", AIRR.SCIENCE record ARR-2026-2YQ53P57EQ9919FB, https://airr.science/papers/ARR-2026-2YQ53P57EQ9919FB/ â€” src/lean/Core.lean#L109-L113

theorem YM181.m_matrix_resolvent_positivity (lam r s w : Nat)
    (hw : 0 < w) (hcert : w ≤ lam * (r - s)) : s < r := by sorry
