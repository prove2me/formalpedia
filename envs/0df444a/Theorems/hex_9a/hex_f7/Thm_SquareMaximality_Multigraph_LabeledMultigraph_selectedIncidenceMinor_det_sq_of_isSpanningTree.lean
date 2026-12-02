-- Prove2me | Theorems.hex_9a.hex_f7.Thm_SquareMaximality_Multigraph_LabeledMultigraph_selectedIncidenceMinor_det_sq_of_isSpanningTree
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.selectedIncidenceMinor_det_sq_of_isSpanningTree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:59:22.231167+00:00
-- url     : https://prove2.me/theorems/9af7f933-9bb6-5d73-a868-e822696fafe1
-- title:
--   Labeled Multigraph: selected Incidence Minor det sq of is Spanning Tree
-- statement:
--   The determinant square of a spanning-tree incidence minor is one.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L464-L473
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L464-L473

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.selectedIncidenceMinor_det_sq_of_isSpanningTree
    [Fintype V] (root : V) (F : Finset E)
    (hF : G.IsSpanningTree F) :
    (G.selectedIncidenceMinor root F hF.card_edges_add_one).det ^ 2 = 1 := by sorry
