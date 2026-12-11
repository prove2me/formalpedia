-- Prove2me | Theorems.hex_84.hex_b2.Thm_DynApproxIdx_Main_native_rejected_live_frame
-- name    : DynApproxIdx.Main.native_rejected_live_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T08:15:42.502134+00:00
-- url     : https://prove2.me/theorems/84b2878b-31fb-5f5b-9c6f-7892dbddb8f0
-- title:
--   Writes above the fallback pattern window preserve the live raw text
-- statement:
--   The live raw text of the fallback mode only reads heap cells below the pattern window and other than the operation counter, so any state that agrees with it there holds the same live raw text.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_be.hex_83.Def_DynApproxIdx_Main_NativeRejectedLiveFrame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRejectedLiveFrame

theorem native_rejected_live_frame : NativeRejectedLiveFrame.Spec := by sorry
end DynApproxIdx.Main
