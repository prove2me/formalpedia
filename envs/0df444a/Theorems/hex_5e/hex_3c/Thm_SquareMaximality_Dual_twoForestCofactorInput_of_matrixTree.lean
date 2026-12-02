-- Prove2me | Theorems.hex_5e.hex_3c.Thm_SquareMaximality_Dual_twoForestCofactorInput_of_matrixTree
-- name    : SquareMaximality.Dual.twoForestCofactorInput_of_matrixTree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:22:38.114737+00:00
-- url     : https://prove2.me/theorems/5e3cef12-7620-5f92-a446-1ef05f643d81
-- title:
--   Dual: two Forest Cofactor Input of matrix Tree
-- statement:
--   The all-minors interface used below is a theorem, not a new trust
--   boundary: it is constructed from the existing labelled Matrix--Tree input.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L593-L600
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L593-L600

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u

theorem SquareMaximality.Dual.twoForestCofactorInput_of_matrixTree
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0}) :
    TwoForestCofactorInput := by sorry
