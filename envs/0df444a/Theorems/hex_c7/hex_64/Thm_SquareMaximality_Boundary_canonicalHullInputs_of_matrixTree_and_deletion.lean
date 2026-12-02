-- Prove2me | Theorems.hex_c7.hex_64.Thm_SquareMaximality_Boundary_canonicalHullInputs_of_matrixTree_and_deletion
-- name    : SquareMaximality.Boundary.canonicalHullInputs_of_matrixTree_and_deletion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:15:38.340873+00:00
-- url     : https://prove2.me/theorems/c7643cad-5349-5cff-93ff-3d2fb1d2f01a
-- title:
--   Boundary: canonical Hull Inputs of matrix Tree and deletion
-- statement:
--   Once the explicit planar deletion equivalences are available, the
--   generic labelled Matrix--Tree theorem supplies every factor estimate in the
--   normalized hull argument.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/MatrixTreeCompletion.lean#L41-L65
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/MatrixTreeCompletion.lean#L41-L65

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

theorem SquareMaximality.Boundary.canonicalHullInputs_of_matrixTree_and_deletion
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    (hDeletion : CanonicalVacancyDeletionInput) :
    CanonicalHullInputs squareLatticeEntropy := by sorry
