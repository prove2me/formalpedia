-- Prove2me | Theorems.hex_91.hex_4b.Thm_SquareMaximality_ClosedWalk_centralLogGenerating_eq_closedForm
-- name    : SquareMaximality.ClosedWalk.centralLogGenerating_eq_closedForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:26.568449+00:00
-- url     : https://prove2.me/theorems/914b31dd-e895-5076-85ac-4660d4eefed4
-- title:
--   Closed Walk: central Log Generating eq closed Form
-- statement:
--   Exact open-disk evaluation of the logarithmic central-binomial series.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L346-L361
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L346-L361

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
set_option autoImplicit true
open SquareMaximality
open SquareMaximality.ClosedWalk
open Filter Finset
open scoped Topology

theorem SquareMaximality.ClosedWalk.centralLogGenerating_eq_closedForm {t : ℝ} (ht : |t| < 1) :
    centralLogGenerating t = centralLogClosedForm t := by sorry
