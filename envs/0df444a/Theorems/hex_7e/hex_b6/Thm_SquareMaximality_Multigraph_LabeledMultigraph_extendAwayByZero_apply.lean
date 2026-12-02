-- Prove2me | Theorems.hex_7e.hex_b6.Thm_SquareMaximality_Multigraph_LabeledMultigraph_extendAwayByZero_apply
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.extendAwayByZero_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:59:02.257488+00:00
-- url     : https://prove2.me/theorems/7eb68a4a-335c-52c5-b243-6eabbf018a31
-- title:
--   Labeled Multigraph: extend Away By Zero apply
-- statement:
--   The Labeled Multigraph construction uses the extend Away By Zero apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L353-L356
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L353-L356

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.extendAwayByZero_apply [Fintype V] (root : V)
    (x : AwayFrom root → ℤ) (v : AwayFrom root) :
    G.extendAwayByZero root x v.1 = x v := by sorry
