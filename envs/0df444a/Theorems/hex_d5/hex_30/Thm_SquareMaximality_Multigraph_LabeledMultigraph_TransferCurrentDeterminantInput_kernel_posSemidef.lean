-- Prove2me | Theorems.hex_d5.hex_30.Thm_SquareMaximality_Multigraph_LabeledMultigraph_TransferCurrentDeterminantInput_kernel_posSemidef
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.TransferCurrentDeterminantInput.kernel_posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:26:03.067081+00:00
-- url     : https://prove2.me/theorems/d530a67d-d4cd-5c59-a3a4-cafc532a903f
-- title:
--   Transfer Current Determinant Input: kernel pos Semidef
-- statement:
--   The transfer-current kernel is positive semidefinite because the
--   interface exposes it as a Gram matrix.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/TransferCurrent.lean#L42-L44
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/TransferCurrent.lean#L42-L44

import Definitions.hex_f4.hex_c3.Def_SquareMaximality_Multigraph_HadamardFischer
import Definitions.hex_3c.hex_88.Def_SquareMaximality_Multigraph_TransferCurrent
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph
open scoped BigOperators Matrix
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E]
open SquareMaximality.Multigraph.LabeledMultigraph.TransferCurrentDeterminantInput
variable {G}

theorem SquareMaximality.Multigraph.LabeledMultigraph.TransferCurrentDeterminantInput.kernel_posSemidef (d : G.TransferCurrentDeterminantInput) :
    (d.transferFactorᴴ * d.transferFactor).PosSemidef := by sorry
