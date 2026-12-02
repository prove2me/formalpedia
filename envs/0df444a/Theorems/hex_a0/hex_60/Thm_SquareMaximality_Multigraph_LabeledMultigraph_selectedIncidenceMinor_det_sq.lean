-- Prove2me | Theorems.hex_a0.hex_60.Thm_SquareMaximality_Multigraph_LabeledMultigraph_selectedIncidenceMinor_det_sq
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.selectedIncidenceMinor_det_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:59:28.190958+00:00
-- url     : https://prove2.me/theorems/a060a6d8-f5ea-5816-be34-355c2c6b1b90
-- title:
--   Labeled Multigraph: selected Incidence Minor det sq
-- statement:
--   Exact classification of a square selected incidence minor.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L555-L575
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L555-L575

import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
open scoped BigOperators Matrix Polynomial
noncomputable section
universe uV uE
variable {V : Type uV} {E : Type uE} [DecidableEq V]
    (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeProofDecidableEqE
attribute [local instance 100] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeProofDecidable

theorem SquareMaximality.Multigraph.LabeledMultigraph.selectedIncidenceMinor_det_sq
    [Fintype V] (root : V) (F : Finset E)
    (hcard : F.card + 1 = Fintype.card V) :
    (G.selectedIncidenceMinor root F hcard).det ^ 2 =
      if G.IsSpanningTree F then 1 else 0 := by sorry
