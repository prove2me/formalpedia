-- Prove2me | Theorems.hex_8a.hex_e7.Thm_SquareMaximality_Multigraph_HadamardFischer_det_le_one_of_posSemidef_one_sub
-- name    : SquareMaximality.Multigraph.HadamardFischer.det_le_one_of_posSemidef_one_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:25:38.678242+00:00
-- url     : https://prove2.me/theorems/8ae7a8e5-f327-5c79-a20e-0c99854071ee
-- title:
--   Hadamard Fischer: det le one of pos Semidef one sub
-- statement:
--   A positive-semidefinite contraction has determinant at most one.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/HadamardFischer.lean#L22-L42
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/HadamardFischer.lean#L22-L42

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

theorem SquareMaximality.Multigraph.HadamardFischer.det_le_one_of_posSemidef_one_sub
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (hOneSub : (1 - A).PosSemidef) : Matrix.det A ≤ 1 := by sorry
