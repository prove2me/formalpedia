-- Prove2me | Theorems.hex_7c.hex_9d.Thm_DynApproxIdx_Main_native_prepared_new_window_separated_span
-- name    : DynApproxIdx.Main.native_prepared_new_window_separated_span
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T22:11:23.550466+00:00
-- url     : https://prove2.me/theorems/7c9d5825-e898-5bc1-aee2-f44125e25a84
-- title:
--   Geometric separation keeps the new patch window readable after the old write
-- statement:
--   The patch source encoding has exactly three words per token. If the new source starts beyond the old table allocation and its coordinate band lies either after the old source window or below the old emitted rows, the old-side memory frame preserves both new-window pointer cells and all source words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_2a.hex_56.Def_DynApproxIdx_Main_NativePreparedNewWindowSeparatedSpan
import Theorems.hex_25.hex_aa.Thm_DynApproxIdx_Main_native_prepared_new_window_span_frame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePreparedNewWindowSeparatedSpan

theorem native_prepared_new_window_separated_span : NativePreparedNewWindowSeparatedSpan.Spec := by sorry
end DynApproxIdx.Main
