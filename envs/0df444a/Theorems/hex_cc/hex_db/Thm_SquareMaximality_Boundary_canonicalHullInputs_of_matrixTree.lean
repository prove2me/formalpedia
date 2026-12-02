-- Prove2me | Theorems.hex_cc.hex_db.Thm_SquareMaximality_Boundary_canonicalHullInputs_of_matrixTree
-- name    : SquareMaximality.Boundary.canonicalHullInputs_of_matrixTree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:15:50.13277+00:00
-- url     : https://prove2.me/theorems/ccdbdcd8-5934-5826-a98e-259859105f11
-- title:
--   Boundary: canonical Hull Inputs of matrix Tree
-- statement:
--   Complete normalized-hull estimate parameterized by the Matrix--Tree
--   interface.  `Paper.lean` supplies its proved implementation; all planar,
--   Tapp, determinant-series, and correlation inputs are constructed here.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/MatrixTreeCompletion.lean#L70-L74
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/MatrixTreeCompletion.lean#L70-L74

import Definitions.hex_cc.hex_42.Def_SquareMaximality_Boundary_Completion
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_2e.hex_c0.Def_SquareMaximality_Dual_CanonicalVacancyDeletion
import Definitions.hex_b8.hex_b7.Def_SquareMaximality_Dual_TappRayleigh
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.canonicalHullInputs_of_matrixTree
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0}) :
    CanonicalHullInputs squareLatticeEntropy := by sorry
