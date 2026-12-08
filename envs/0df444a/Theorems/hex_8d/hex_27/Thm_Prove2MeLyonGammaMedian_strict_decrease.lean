-- Prove2me | Theorems.hex_8d.hex_27.Thm_Prove2MeLyonGammaMedian_strict_decrease
-- name    : Prove2MeLyonGammaMedian.strict_decrease
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:56.508552+00:00
-- url     : https://prove2.me/theorems/8d278ed6-8034-5e2d-a5e6-9fbba82a325b
-- title:
--   Exact strict decrease on the positive half-line
-- statement:
--   Every positive gamma shape parameter has a unique positive median. For 0<a<b, the adjusted value 2^(1/b)m(b)−b is strictly less than 2^(1/a)m(a)−a. [Original source](https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0288601) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/lyon-gamma-median/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/lyon-gamma-median/ROOT_REVIEW.md)
-- source:
--   Richard F. Lyon, Tight bounds for the median of a gamma distribution, 2023; also arXiv:2611.14429v1, §3, https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0288601

import Definitions.hex_c1.hex_99.Def_Prove2MeLyonGammaMedian

open Prove2MeLyonGammaMedian

open scoped BigOperators

theorem Prove2MeLyonGammaMedian.strict_decrease :
    (∀ a : ℝ, 0 < a → ∃! m : ℝ, Median a m) ∧
    ∀ a b ma mb : ℝ, 0 < a → a < b → Median a ma → Median b mb →
      (2 : ℝ)^(1/b)*mb-b < (2 : ℝ)^(1/a)*ma-a := by sorry
