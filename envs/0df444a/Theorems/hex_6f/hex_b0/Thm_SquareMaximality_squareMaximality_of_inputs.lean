-- Prove2me | Theorems.hex_6f.hex_b0.Thm_SquareMaximality_squareMaximality_of_inputs
-- name    : SquareMaximality.squareMaximality_of_inputs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:16.007725+00:00
-- url     : https://prove2.me/theorems/6fb0ed19-001f-5832-85d9-19c84ab78c89
-- title:
--   Square Maximality: square Maximality of inputs
-- statement:
--   The square-maximality conclusion follows from matching rectangular and hull penalties.
--
--   The constant `κ` is arbitrary: its actual evaluation as `4 * Catalan / π` is irrelevant to this
--   assembly because it cancels exactly.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Main.lean#L21-L51
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Main.lean#L21-L51

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.squareMaximality_of_inputs
    {κ : ℝ} (inputs : MaximalityInputs κ)
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S ≤ tauRect n n := by sorry
