-- Prove2me | Theorems.hex_d0.hex_50.Thm_LinearSwapRegretCore_appendix_g_sensitivity_and_mercator
-- name    : LinearSwapRegretCore.appendix_g_sensitivity_and_mercator
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:53:18.33641+00:00
-- url     : https://prove2.me/theorems/d0500ede-e5fb-5f7a-9189-a37a5c8fc753
-- title:
--   Appendix g sensitivity and mercator: Theorem 4 (Universal Appendix-G Sensitivity Inequality & Exact Rational Mercator Margin):
-- statement:
--   Theorem 4 (Universal Appendix-G Sensitivity Inequality & Exact Rational Mercator Margin):
--       (a) For every integer r >= 1, 4*r^2 + r <= 5*r^2 (cleared denominator form of 2r^2 + r/2 <= (5/2)r^2);
--       (b) Exact Mercator certification chain: 23581/34020 < 11/15 and 1 - 11/15 = 4/15 > 1/16!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LinearSwapRegretCore.appendix_g_sensitivity_and_mercator` from `lean/LinearSwapRegretCore.lean` (`ARR-2026-5G4EGTRH2N9FGTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Linear Swap Regret in Polyhedral Games", AIRR.SCIENCE record ARR-2026-5G4EGTRH2N9FGTXD, https://airr.science/papers/ARR-2026-5G4EGTRH2N9FGTXD/ (DOI: 10.5281/zenodo.24646550) â€” lean/LinearSwapRegretCore.lean#L174-L184

import Definitions.hex_71.hex_53.Def_LinearSwapRegretCore_9FGTXD

open LinearSwapRegretCore

theorem LinearSwapRegretCore.appendix_g_sensitivity_and_mercator (r : Int) (hr : 1 ≤ r) :
    (4 * (r * r) + r ≤ 5 * (r * r)) ∧
    (23581 * 15 < 34020 * 11 ∧ 4 * 16 > 1 * 15) := by sorry
