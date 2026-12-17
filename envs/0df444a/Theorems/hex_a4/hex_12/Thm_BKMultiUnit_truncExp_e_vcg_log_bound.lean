-- Prove2me | Theorems.hex_a4.hex_12.Thm_BKMultiUnit_truncExp_e_vcg_log_bound
-- name    : BKMultiUnit.truncExp_e_vcg_log_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:01:40.603991+00:00
-- url     : https://prove2.me/theorems/a41224f5-4640-5417-b40c-831fbeaeeb1d
-- title:
--   Logarithmic upper bound on revenue at truncation e
-- statement:
--   For $n\ge1$ units, $n+k$ buyers and the exponential law truncated at $e$, VCG revenue satisfies
--   $$
--   \mathrm{RevVCG}_{n:n+k}(F_{(0,e)})\le e n\log((n+k)/n).
--   $$
--   This is the comparison used to lower-bound the number of additional buyers required for full optimality.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Appendix E.1, proof of Theorem 3.2, p. 47, lower-bound display (a)–(b).

import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp

open MeasureTheory
open scoped ENNReal

theorem BKMultiUnit.truncExp_e_vcg_log_bound (n k : ℕ) (hn : 1 ≤ n) :
    revVCG n (n+k) (truncExp (Real.exp 1)) ≤
      ENNReal.ofReal (Real.exp 1 * n * Real.log (((n+k : ℕ) : ℝ) / n)) := by sorry
