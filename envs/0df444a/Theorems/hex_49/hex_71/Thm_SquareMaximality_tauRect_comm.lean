-- Prove2me | Theorems.hex_49.hex_71.Thm_SquareMaximality_tauRect_comm
-- name    : SquareMaximality.tauRect_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:54.177605+00:00
-- url     : https://prove2.me/theorems/49716ee0-2d16-558a-97be-092d9f6bba06
-- title:
--   Square Maximality: tau Rect comm
-- statement:
--   Rectangular spanning-tree counts are symmetric in the two side lengths.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Infrastructure.lean#L208-L210
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Infrastructure.lean#L208-L210

import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph

theorem SquareMaximality.tauRect_comm (r s : ℕ) : tauRect r s = tauRect s r := by sorry
