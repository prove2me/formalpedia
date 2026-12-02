-- Prove2me | Theorems.hex_4b.hex_03.Thm_SquareMaximality_Rectangle_AnalyticInputs_second_branch_strict
-- name    : SquareMaximality.Rectangle.AnalyticInputs.second_branch_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:44.268979+00:00
-- url     : https://prove2.me/theorems/4b03e142-e94b-5df2-908b-b25b9226a5d4
-- title:
--   Analytic Inputs: second branch strict
-- statement:
--   The strict estimate in the manuscript's second branch, `n ≤ r ≤ s`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L301-L333
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L301-L333

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)

theorem SquareMaximality.Rectangle.AnalyticInputs.second_branch_strict (h : AnalyticInputs κ) {n r s : ℕ}
    (hn : 0 < n) (hnr : n ≤ r) (hrs : r ≤ s)
    (harea : n ^ 2 ≤ r * s) (hne : (r, s) ≠ (n, n)) :
    Real.log (tauRect r s : ℝ) - Real.log (tauRect n n : ℝ) <
      κ * ((r * s - n ^ 2 : ℕ) : ℝ) := by sorry
