-- Prove2me | Theorems.hex_ae.hex_95.Thm_YM181_weighted_orbit_contraction_margin
-- name    : YM181.weighted_orbit_contraction_margin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:14:37.337056+00:00
-- url     : https://prove2.me/theorems/ae95bf00-e8d4-5e72-8775-6ed00988c24d
-- title:
--   Weighted orbit contraction margin
-- statement:
--   ============================================================================ Theorem 4: Weighted Orbit Contraction Strict Spectral-Gap Margin (Thm 3.1) If out_w < w for orbit weight w, then w - out_w > 0 and (w - out_w) + out_w = w. ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM181.weighted_orbit_contraction_margin` from `src/lean/Core.lean` (`ARR-2026-2YQ53P57EQ9919FB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sixty-Four-Link Hyper-Block (B_64) Infinite-Volume Tiling of Four-Dimensional D_4, Entrywise Vectorized Glauber-Poincare Resolvents, and Exact S^3 Bessel Odd-Qu", AIRR.SCIENCE record ARR-2026-2YQ53P57EQ9919FB, https://airr.science/papers/ARR-2026-2YQ53P57EQ9919FB/ â€” src/lean/Core.lean#L120-L132

theorem YM181.weighted_orbit_contraction_margin (out_w w : Nat) (h : out_w < w) :
    0 < w - out_w ∧ (w - out_w) + out_w = w := by sorry
