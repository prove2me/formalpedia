-- Prove2me | Theorems.hex_5f.hex_8e.Thm_SquareMaximality_Multigraph_HadamardFischer_det_principal_union_le
-- name    : SquareMaximality.Multigraph.HadamardFischer.det_principal_union_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:25:43.503084+00:00
-- url     : https://prove2.me/theorems/5f8e6f7c-c258-5c42-a191-24abfbb76d4e
-- title:
--   Hadamard Fischer: det principal union le
-- statement:
--   Two-set principal-minor form of Hadamard--Fischer.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/HadamardFischer.lean#L175-L216
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/HadamardFischer.lean#L175-L216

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

theorem SquareMaximality.Multigraph.HadamardFischer.det_principal_union_le
    {E : Type*} [Fintype E] [DecidableEq E]
    {K : Matrix E E ℝ} (hK : K.PosSemidef)
    (F H : Finset E) (hdisj : Disjoint F H) :
    Matrix.det (principalSubmatrix K (F ∪ H)) ≤
      Matrix.det (principalSubmatrix K F) *
        Matrix.det (principalSubmatrix K H) := by sorry
