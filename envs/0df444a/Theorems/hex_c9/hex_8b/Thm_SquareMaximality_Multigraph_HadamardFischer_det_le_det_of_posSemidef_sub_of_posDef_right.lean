-- Prove2me | Theorems.hex_c9.hex_8b.Thm_SquareMaximality_Multigraph_HadamardFischer_det_le_det_of_posSemidef_sub_of_posDef_right
-- name    : SquareMaximality.Multigraph.HadamardFischer.det_le_det_of_posSemidef_sub_of_posDef_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:25:41.414276+00:00
-- url     : https://prove2.me/theorems/c98b4ed4-b8a1-51d3-924c-1166f541e52c
-- title:
--   Hadamard Fischer: det le det of pos Semidef sub of pos Def right
-- statement:
--   Determinant is monotone below a positive-definite upper matrix in the
--   Loewner order.  The proof normalizes by the positive square root of `D`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/HadamardFischer.lean#L46-L106
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/HadamardFischer.lean#L46-L106

import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_f4.hex_c3.Def_SquareMaximality_Multigraph_HadamardFischer
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph
open SquareMaximality.Multigraph.HadamardFischer
open scoped BigOperators Matrix MatrixOrder

theorem SquareMaximality.Multigraph.HadamardFischer.det_le_det_of_posSemidef_sub_of_posDef_right
    {n : Type*} [Fintype n] [DecidableEq n]
    {A D : Matrix n n ℝ} (hA : A.PosSemidef)
    (hSub : (D - A).PosSemidef) (hD : D.PosDef) :
    Matrix.det A ≤ Matrix.det D := by sorry
