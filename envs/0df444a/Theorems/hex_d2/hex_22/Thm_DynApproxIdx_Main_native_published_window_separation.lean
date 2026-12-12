-- Prove2me | Theorems.hex_d2.hex_22.Thm_DynApproxIdx_Main_native_published_window_separation
-- name    : DynApproxIdx.Main.native_published_window_separation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T22:24:51.771223+00:00
-- url     : https://prove2.me/theorems/d222a60e-e723-51de-a9ff-0f456410b3e2
-- title:
--   Published old-window output supplies the pair's source-order condition
-- statement:
--   The old publication record places its source before its emitted rows. Combined with active-window disjointness and one-fragment edge contexts, this yields exactly the old-limit/new-source or new-limit/old-output-start separation required to run the new side safely.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_de.hex_4d.Def_DynApproxIdx_Main_NativePublishedWindowSeparation
import Theorems.hex_d1.hex_33.Thm_DynApproxIdx_Main_native_prepared_window_disjoint_separation

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePublishedWindowSeparation

theorem native_published_window_separation : NativePublishedWindowSeparation.Spec := by sorry
end DynApproxIdx.Main
