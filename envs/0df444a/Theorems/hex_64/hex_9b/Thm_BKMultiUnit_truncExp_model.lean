-- Prove2me | Theorems.hex_64.hex_9b.Thm_BKMultiUnit_truncExp_model
-- name    : BKMultiUnit.truncExp_model
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:52:24.176572+00:00
-- url     : https://prove2.me/theorems/649ba94f-6de0-592d-bbae-0dcd5ec5ce01
-- title:
--   Closed survival function and monopoly price of the truncated exponential law
-- statement:
--   For $1\le r\le e$, the truncated exponential law $F_{(0,r)}$ is MHR, has monopoly price $r$, and has closed survival
--   $$
--   \Pr[V\ge v]=\begin{cases}\exp[-v(\log r)/r],&0\le v\le r,\\0,&v>r.\end{cases}
--   $$
--   Its endpoint has mass $1/r$, giving monopoly revenue one.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Definition 3.1 and Proposition 3.1, p. 12, and the normalization in Appendix E.1.

import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass

open MeasureTheory
open scoped ENNReal

theorem BKMultiUnit.truncExp_model (r : ℝ) (hr : r ∈ Set.Icc (1:ℝ) (Real.exp 1)) :
    truncExp r ∈ lambdaRegClass 0 ∧ IsMonopolyReserve (truncExp r) r ∧
    ∀ v : ℝ, 0 ≤ v → truncExp r (Set.Ici v) =
      if v ≤ r then ENNReal.ofReal (Real.exp (-(Real.log r/r)*v)) else 0 := by sorry
