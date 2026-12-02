-- Prove2me | Theorems.hex_67.hex_75.Thm_SquareMaximality_Multigraph_LabeledMultigraph_selectedIncidenceMinor_det_mem_sign
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.selectedIncidenceMinor_det_mem_sign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:59:05.289999+00:00
-- url     : https://prove2.me/theorems/67750789-92c6-5eeb-9a4a-2ed303559eb1
-- title:
--   Labeled Multigraph: selected Incidence Minor det mem sign
-- statement:
--   The Labeled Multigraph construction uses the selected Incidence Minor det mem sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L336-L342
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L336-L342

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.selectedIncidenceMinor_det_mem_sign [Fintype V]
    (root : V) (F : Finset E) (hcard : F.card + 1 = Fintype.card V) :
    (G.selectedIncidenceMinor root F hcard).det ∈ Set.range SignType.cast := by sorry
