-- Prove2me | Theorems.hex_5b.hex_3a.Thm_SquareMaximality_Boundary_unmarkedVerticalRuns_eq_internalVerticalRuns
-- name    : SquareMaximality.Boundary.unmarkedVerticalRuns_eq_internalVerticalRuns
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:01.343977+00:00
-- url     : https://prove2.me/theorems/5b3a9162-3387-50a5-ada8-3ad7ad9b9680
-- title:
--   Boundary: unmarked Vertical Runs eq internal Vertical Runs
-- statement:
--   The Boundary construction uses the unmarked Vertical Runs eq internal Vertical Runs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L225-L232
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L225-L232

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.unmarkedVerticalRuns_eq_internalVerticalRuns (R S : ℕ) (V : Finset LatticePoint) :
    unmarkedVerticalRuns R S V = internalVerticalRuns R S V := by sorry
