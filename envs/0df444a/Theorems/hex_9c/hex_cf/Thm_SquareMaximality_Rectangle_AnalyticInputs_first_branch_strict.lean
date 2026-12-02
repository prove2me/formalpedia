-- Prove2me | Theorems.hex_9c.hex_cf.Thm_SquareMaximality_Rectangle_AnalyticInputs_first_branch_strict
-- name    : SquareMaximality.Rectangle.AnalyticInputs.first_branch_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:30.474901+00:00
-- url     : https://prove2.me/theorems/9ccf438b-83fd-54cf-a6f3-ebebe90393ec
-- title:
--   Analytic Inputs: first branch strict
-- statement:
--   The strict estimate in the manuscript's first branch, `r ≤ n ≤ s`.
--   This is the formal counterpart of equation `first-rectangle-telescope` and the
--   paragraph following it.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L122-L198
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L122-L198

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)

theorem SquareMaximality.Rectangle.AnalyticInputs.first_branch_strict (h : AnalyticInputs κ) {n r s : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hrs : r ≤ n) (hns : n ≤ s)
    (harea : n ^ 2 ≤ r * s) (hne : (r, s) ≠ (n, n)) :
    Real.log (tauRect r s : ℝ) - Real.log (tauRect n n : ℝ) <
      κ * ((r * s - n ^ 2 : ℕ) : ℝ) := by sorry
