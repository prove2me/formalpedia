-- Prove2me | Theorems.hex_c2.hex_7c.Thm_SquareMaximality_ClosedWalk_summable_integral_norm_sineLogTerm
-- name    : SquareMaximality.ClosedWalk.summable_integral_norm_sineLogTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:14:02.334085+00:00
-- url     : https://prove2.me/theorems/c27c415d-1e5f-572e-90f1-07e04cfabe83
-- title:
--   Closed Walk: summable integral norm sine Log Term
-- statement:
--   The Closed Walk construction uses the summable integral norm sine Log Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L213-L218
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L213-L218

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology

theorem SquareMaximality.ClosedWalk.summable_integral_norm_sineLogTerm :
    Summable (fun n : ℕ =>
      ∫ θ, ‖sineLogTerm n θ‖
        ∂(volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2)))) := by sorry
