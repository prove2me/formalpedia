-- Prove2me | Theorems.hex_5e.hex_a6.Thm_SquareMaximality_Dual_spanningForestCount_eq_reducedLaplacian_det_of_matrixTree
-- name    : SquareMaximality.Dual.spanningForestCount_eq_reducedLaplacian_det_of_matrixTree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:22:52.49624+00:00
-- url     : https://prove2.me/theorems/5ea6c81e-58aa-54f1-92ca-0924dbab5d8f
-- title:
--   Dual: spanning Forest Count eq reduced Laplacian det of matrix Tree
-- statement:
--   The ordinary cofactor half of the needed all-minors identity follows
--   directly from the labelled Matrix--Tree interface.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L186-L201
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L186-L201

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

theorem SquareMaximality.Dual.spanningForestCount_eq_reducedLaplacian_det_of_matrixTree
    (hMatrixTree : LabeledMultigraphCofactorInput.{u, u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (root : V) :
    (spanningForestCount G : ℝ) =
      (rayleighReducedLaplacian G root).det := by sorry
