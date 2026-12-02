-- Prove2me | Theorems.hex_85.hex_ee.Thm_SquareMaximality_ClosedWalk_hasSum_evenCentralLogTerm
-- name    : SquareMaximality.ClosedWalk.hasSum_evenCentralLogTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:13:14.384156+00:00
-- url     : https://prove2.me/theorems/85ee9bd6-d919-53eb-9b49-0c80042c1926
-- title:
--   Closed Walk: has Sum even Central Log Term
-- statement:
--   `HasSum` form of `tsum_evenCentralLogTerm`, packaging convergence and
--   the exact endpoint value in one statement.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L538-L541
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L538-L541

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

theorem SquareMaximality.ClosedWalk.hasSum_evenCentralLogTerm :
    HasSum evenCentralLogTerm (Real.log (4 / (1 + Real.sqrt 2))) := by sorry
