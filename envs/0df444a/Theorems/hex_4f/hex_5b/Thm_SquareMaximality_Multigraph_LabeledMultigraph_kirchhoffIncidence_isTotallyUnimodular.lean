-- Prove2me | Theorems.hex_4f.hex_5b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_kirchhoffIncidence_isTotallyUnimodular
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.kirchhoffIncidence_isTotallyUnimodular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:58:59.745336+00:00
-- url     : https://prove2.me/theorems/4f5bec71-df3d-55e5-9d60-4d6b502006f5
-- title:
--   Labeled Multigraph: kirchhoff Incidence is Totally Unimodular
-- statement:
--   The signed incidence matrix of an edge-labelled multigraph is totally
--   unimodular.  Loops give zero columns and parallel labels give separate,
--   identically shaped columns.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L152-L210
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L152-L210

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.kirchhoffIncidence_isTotallyUnimodular :
    G.kirchhoffIncidence.IsTotallyUnimodular := by sorry
