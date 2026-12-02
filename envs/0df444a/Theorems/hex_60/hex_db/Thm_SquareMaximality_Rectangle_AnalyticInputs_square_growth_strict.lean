-- Prove2me | Theorems.hex_60.hex_db.Thm_SquareMaximality_Rectangle_AnalyticInputs_square_growth_strict
-- name    : SquareMaximality.Rectangle.AnalyticInputs.square_growth_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:35.644424+00:00
-- url     : https://prove2.me/theorems/60db7908-900c-5f84-bbd7-5850cad3834b
-- title:
--   Analytic Inputs: square growth strict
-- statement:
--   Strict version of equation `square-growth-summed`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L254-L273
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L254-L273

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)

theorem SquareMaximality.Rectangle.AnalyticInputs.square_growth_strict (h : AnalyticInputs κ) {n r : ℕ}
    (hn : 0 < n) (hnr : n < r) :
    Real.log (tauRect r r : ℝ) - Real.log (tauRect n n : ℝ) <
      κ * ((r : ℝ) ^ 2 - (n : ℝ) ^ 2) := by sorry
