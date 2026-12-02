-- Prove2me | Theorems.hex_7a.hex_d2.Thm_SquareMaximality_paper_squareMaximality_of_penalties
-- name    : SquareMaximality.paper_squareMaximality_of_penalties
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:19.387225+00:00
-- url     : https://prove2.me/theorems/7ad2fce0-1f59-52d7-9c3d-80e72fe53cda
-- title:
--   Square Maximality: paper square Maximality of penalties
-- statement:
--   The manuscript's non-strict theorem, conditional on its named inputs.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Main.lean#L92-L96
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Main.lean#L92-L96

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.paper_squareMaximality_of_penalties
    (inputs : MaximalityInputs squareLatticeEntropy)
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S ≤ tauRect n n := by sorry
