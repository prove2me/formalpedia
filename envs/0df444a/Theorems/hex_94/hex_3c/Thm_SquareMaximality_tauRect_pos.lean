-- Prove2me | Theorems.hex_94.hex_3c.Thm_SquareMaximality_tauRect_pos
-- name    : SquareMaximality.tauRect_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:53.966754+00:00
-- url     : https://prove2.me/theorems/943c63bd-90ef-5b65-baf2-1023c9703f66
-- title:
--   Square Maximality: tau Rect pos
-- statement:
--   A positive-size rectangular grid has at least one spanning tree.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Infrastructure.lean#L300-L303
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Infrastructure.lean#L300-L303

import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph

theorem SquareMaximality.tauRect_pos {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    0 < tauRect r s := by sorry
