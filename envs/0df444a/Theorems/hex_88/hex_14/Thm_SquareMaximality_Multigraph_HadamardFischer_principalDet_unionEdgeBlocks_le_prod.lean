-- Prove2me | Theorems.hex_88.hex_14.Thm_SquareMaximality_Multigraph_HadamardFischer_principalDet_unionEdgeBlocks_le_prod
-- name    : SquareMaximality.Multigraph.HadamardFischer.principalDet_unionEdgeBlocks_le_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:25:56.868864+00:00
-- url     : https://prove2.me/theorems/88141be6-a501-5523-b241-374a8e42e3ad
-- title:
--   Hadamard Fischer: principal Det union Edge Blocks le prod
-- statement:
--   Instance-independent form of the finite-family inequality.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/HadamardFischer.lean#L260-L269
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/HadamardFischer.lean#L260-L269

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

theorem SquareMaximality.Multigraph.HadamardFischer.principalDet_unionEdgeBlocks_le_prod
    {E ι : Type*} [Fintype E] [Fintype ι]
    {K : Matrix E E ℝ} (hK : K.PosSemidef)
    (F : ι → Finset E)
    (hdisj : Pairwise fun i j => Disjoint (F i) (F j)) :
    principalDet K (LabeledMultigraph.unionEdgeBlocks F) ≤
      ∏ i, principalDet K (F i) := by sorry
