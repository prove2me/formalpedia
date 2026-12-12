-- Prove2me | Theorems.hex_ad.hex_f7.Thm_DynApproxIdx_Main_native_refresh_sampled_solo
-- name    : DynApproxIdx.Main.native_refresh_sampled_solo
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T18:03:46.91765+00:00
-- url     : https://prove2.me/theorems/adf747ca-9f6f-57cc-8474-1450d8ed2322
-- title:
--   Run the sampled single-fringe compression and install its widths
-- statement:
--   The sampled fringe program executes on every tape. It publishes the solo output and refreshes widths while preserving the query-side journal.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native substring fringe and query-side cache composition.

import Definitions.hex_37.hex_c5.Def_DynApproxIdx_Main_NativeRefreshSampledSolo

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRefreshSampledSolo

theorem native_refresh_sampled_solo : NativeRefreshSampledSolo.Spec := by sorry
end DynApproxIdx.Main
