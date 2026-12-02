-- Prove2me | Theorems.hex_b0.hex_95.Thm_SquareMaximality_Multigraph_LabeledMultigraph_selectedIncidenceMinor_det_ne_zero_of_isSpanningTree
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.selectedIncidenceMinor_det_ne_zero_of_isSpanningTree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:59:15.035406+00:00
-- url     : https://prove2.me/theorems/b0957c1a-18c7-514d-bd1d-4615e4850d59
-- title:
--   Labeled Multigraph: selected Incidence Minor det ne zero of is Spanning Tree
-- statement:
--   A selected square incidence minor is nonsingular whenever the selected
--   labels form a spanning tree.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L450-L461
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L450-L461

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.selectedIncidenceMinor_det_ne_zero_of_isSpanningTree
    [Fintype V] (root : V) (F : Finset E)
    (hF : G.IsSpanningTree F) :
    (G.selectedIncidenceMinor root F hF.card_edges_add_one).det ≠ 0 := by sorry
