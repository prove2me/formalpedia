-- Prove2me | Theorems.hex_d6.hex_0f.Thm_SquareMaximality_ClosedWalk_boundary_evenClosedWordTerm_eq
-- name    : SquareMaximality.ClosedWalk.boundary_evenClosedWordTerm_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:13:03.572602+00:00
-- url     : https://prove2.me/theorems/d60fa68e-a9ee-59c5-b48f-32e8ba593b1f
-- title:
--   Closed Walk: boundary even Closed Word Term eq
-- statement:
--   The Closed Walk construction uses the boundary even Closed Word Term eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L78-L87
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L78-L87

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

theorem SquareMaximality.ClosedWalk.boundary_evenClosedWordTerm_eq (a : ℕ) :
    Boundary.evenClosedWordTerm a =
      normalizedCentralBinom (a + 1) ^ 2 / (2 * (a + 1 : ℝ)) := by sorry
