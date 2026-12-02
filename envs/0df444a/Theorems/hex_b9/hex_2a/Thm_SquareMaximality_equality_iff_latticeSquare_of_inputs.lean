-- Prove2me | Theorems.hex_b9.hex_2a.Thm_SquareMaximality_equality_iff_latticeSquare_of_inputs
-- name    : SquareMaximality.equality_iff_latticeSquare_of_inputs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:20.835633+00:00
-- url     : https://prove2.me/theorems/b92ac988-6f31-5da5-aae7-5a2fd69571f9
-- title:
--   Square Maximality: equality iff lattice Square of inputs
-- statement:
--   Under the strict rectangular estimate, equality occurs exactly for translated `n × n`
--   lattice squares.  Translation invariance itself is proved in `Infrastructure.lean`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Main.lean#L55-L89
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Main.lean#L55-L89

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.equality_iff_latticeSquare_of_inputs
    {κ : ℝ} (inputs : EqualityInputs κ)
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n := by sorry
