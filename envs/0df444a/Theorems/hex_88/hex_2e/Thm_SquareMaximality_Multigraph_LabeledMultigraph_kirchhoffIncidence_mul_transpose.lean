-- Prove2me | Theorems.hex_88.hex_2e.Thm_SquareMaximality_Multigraph_LabeledMultigraph_kirchhoffIncidence_mul_transpose
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.kirchhoffIncidence_mul_transpose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:59:05.387316+00:00
-- url     : https://prove2.me/theorems/882ede62-39d6-56a8-9314-3f8403a9c3be
-- title:
--   Labeled Multigraph: kirchhoff Incidence mul transpose
-- statement:
--   The integral incidence Gram matrix is exactly the labelled-multigraph
--   Laplacian used by the rest of the development.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L265-L297
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L265-L297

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.kirchhoffIncidence_mul_transpose [Fintype V] [Fintype E] :
    G.kirchhoffIncidence * G.kirchhoffIncidenceᵀ = G.laplacian ℤ := by sorry
