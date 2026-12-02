-- Prove2me | Theorems.hex_be.hex_b5.Thm_SquareMaximality_paper_squareMaximality
-- name    : SquareMaximality.paper_squareMaximality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:25:42.090713+00:00
-- url     : https://prove2.me/theorems/beb549bc-3bfc-5a50-ac8f-4706548855af
-- title:
--   Square Maximality: paper square Maximality
-- statement:
--   The manuscript's square-maximality theorem, with no manuscript-specific
--   or external mathematical hypotheses.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean#L158-L162
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean#L158-L162

import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.paper_squareMaximality
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S ≤ tauRect n n := by sorry
