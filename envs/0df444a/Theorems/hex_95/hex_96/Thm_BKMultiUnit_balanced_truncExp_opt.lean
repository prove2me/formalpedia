-- Prove2me | Theorems.hex_95.hex_96.Thm_BKMultiUnit_balanced_truncExp_opt
-- name    : BKMultiUnit.balanced_truncExp_opt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:00:35.930514+00:00
-- url     : https://prove2.me/theorems/95967297-9e49-5472-bfd2-5adcd58c74a6
-- title:
--   Optimal balanced-market revenue for a truncated exponential
-- statement:
--   For $1\le r\le e$, let $F_{(0,r)}$ be the truncated exponential law. In a balanced market with $n$ buyers and $n$ units,
--   $$
--   \mathrm{RevOPT}_{n:n}(F_{(0,r)})=n.
--   $$
--   This gives a common revenue benchmark throughout the family in the finite-market upper and lower bounds.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Appendix E.1, proof of Theorem 3.2, p. 46, displayed balanced-market optimal revenue identity.

import Definitions.hex_03.hex_d3.Def_BKMultiUnit_revOPT
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp

open MeasureTheory
open scoped ENNReal

theorem BKMultiUnit.balanced_truncExp_opt (n : ℕ) (r : ℝ) (hr : r ∈ Set.Icc (1 : ℝ) (Real.exp 1)) :
    revOPT n n (truncExp r) = (n : ℝ≥0∞) := by sorry
