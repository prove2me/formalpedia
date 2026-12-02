-- Prove2me | Theorems.hex_d1.hex_6a.Thm_SquareMaximality_Dual_wordsOnPageKey_translate_lt
-- name    : SquareMaximality.Dual.wordsOnPageKey_translate_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:22:19.661626+00:00
-- url     : https://prove2.me/theorems/d16a71a3-bea1-5d98-abf9-f19298061e73
-- title:
--   Dual: words On Page Key translate lt
-- statement:
--   Translating both natural-coordinate points preserves words-on-a-page
--   order.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L22-L32
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L22-L32

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.wordsOnPageKey_translate_lt
    {u v : Boundary.LatticePoint} (dx dy : ℕ)
    (h : wordsOnPageKey u < wordsOnPageKey v) :
    wordsOnPageKey (u.1 + dx, u.2 + dy) <
      wordsOnPageKey (v.1 + dx, v.2 + dy) := by sorry
