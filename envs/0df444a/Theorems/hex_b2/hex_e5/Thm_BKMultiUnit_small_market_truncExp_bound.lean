-- Prove2me | Theorems.hex_b2.hex_e5.Thm_BKMultiUnit_small_market_truncExp_bound
-- name    : BKMultiUnit.small_market_truncExp_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:00:49.027484+00:00
-- url     : https://prove2.me/theorems/b2e51a4b-2ca4-5432-aca7-bff688534335
-- title:
--   Finite-market VCG revenue bound through 593 buyers
-- statement:
--   Let $1\le n\le593$ and $1\le r\le e$. For $t_n=\lceil(e^{1/e}-1)n+1.05\log n\rceil$ additional buyers,
--   $$
--   \mathrm{RevVCG}_{n:n+t_n}(F_{(0,r)})\ge n.
--   $$
--   This is the small-market upper bound in Theorem 3.2, expressed on the extremal family. It applies to the whole interval of truncation parameters.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Appendix D and Appendix E.1, proof of Theorem 3.2, p. 46, small-market upper bound.

import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_ef.hex_77.Def_BKMultiUnit_tn

open MeasureTheory
open scoped ENNReal

theorem BKMultiUnit.small_market_truncExp_bound (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 593) (r : ℝ) (hr : r ∈ Set.Icc (1 : ℝ) (Real.exp 1)) :
    (n : ℝ≥0∞) ≤ revVCG n (n + tn n) (truncExp r) := by sorry
