-- Prove2me | Theorems.hex_b5.hex_0c.Thm_SquareMaximality_Dual_squarePrefixMultiplierUpperBound_four_of_matrixTree
-- name    : SquareMaximality.Dual.squarePrefixMultiplierUpperBound_four_of_matrixTree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:15:09.855153+00:00
-- url     : https://prove2.me/theorems/b50c80e2-01e4-57d2-8766-c6934547aff7
-- title:
--   Dual: square Prefix Multiplier Upper Bound four of matrix Tree
-- statement:
--   All square prefix multipliers are at most four, with no remaining local
--   graph-theory assumption.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappRayleigh.lean#L168-L172
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappRayleigh.lean#L168-L172

import Definitions.hex_40.hex_3c.Def_SquareMaximality_Dual_TappWindowScan
import Definitions.hex_5b.hex_f0.Def_SquareMaximality_Dual_TappPrefixBounds
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_b8.hex_b7.Def_SquareMaximality_Dual_TappRayleigh
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
noncomputable section

theorem SquareMaximality.Dual.squarePrefixMultiplierUpperBound_four_of_matrixTree
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0}) :
    SquarePrefixMultiplierUpperBound 4 := by sorry
