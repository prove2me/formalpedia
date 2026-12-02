-- Prove2me | Theorems.hex_82.hex_1c.Thm_SquareMaximality_Multigraph_LabeledMultigraph_kirchhoffIncidence_eq_zero_of_ne
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.kirchhoffIncidence_eq_zero_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:59:00.025505+00:00
-- url     : https://prove2.me/theorems/821c773c-b09f-550a-939f-892646a855a2
-- title:
--   Labeled Multigraph: kirchhoff Incidence eq zero of ne
-- statement:
--   The Labeled Multigraph construction uses the kirchhoff Incidence eq zero of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L58-L61
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L58-L61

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.kirchhoffIncidence_eq_zero_of_ne (v : V) (e : E)
    (hs : v ≠ G.kirchhoffSource e) (ht : v ≠ G.kirchhoffTarget e) :
    G.kirchhoffIncidence v e = 0 := by sorry
