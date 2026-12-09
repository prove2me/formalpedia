-- Prove2me | Theorems.hex_9a.hex_59.Thm_DynApproxIdx_Main_direct_query_stream
-- name    : DynApproxIdx.Main.direct_query_stream
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T14:17:24.338522+00:00
-- url     : https://prove2.me/theorems/9a59d5d4-a2a6-5bed-9558-11ef8a6f451d
-- title:
--   A native constant-space query loop consumes all pattern letters and reports the indicated starts
-- statement:
--   Place the fixed eight instructions at any entry of a word-RAM program. With m pattern letters followed by any pending tail, unsigned counts m,q below half the word range, and a register containing one, the machine takes exactly 4(m+q)+4 steps. It consumes the letters, preserves the tail, and appends q−1,…,0 to the output, including the empty list when q=0. It never completes early at a blocked read. At every step the coin cursor and all memory except the two counters and one discarded-letter cell are unchanged, so at most three additional nonzero cells are in use.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, Query algorithm, p. 46 (PDF p. 48), lines 1881–91. Explicit instruction-level implementation for the published DynBrooks RAM.

import Definitions.hex_64.hex_36.Def_DynApproxIdx_Main_DirectQueryRAM

namespace DynApproxIdx.Main

theorem direct_query_stream : DirectStreamSpec := by sorry

end DynApproxIdx.Main
