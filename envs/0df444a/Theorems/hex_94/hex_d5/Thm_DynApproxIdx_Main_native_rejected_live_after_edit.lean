-- Prove2me | Theorems.hex_94.hex_d5.Thm_DynApproxIdx_Main_native_rejected_live_after_edit
-- name    : DynApproxIdx.Main.native_rejected_live_after_edit
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T08:14:44.530418+00:00
-- url     : https://prove2.me/theorems/94d54248-3f3d-5030-82ea-7afadc2b006b
-- title:
--   A completed fallback edit leaves the live raw text of the edited text
-- statement:
--   After a fallback edit whose result image, configuration, flag and arena word are in place, the memory again holds the live raw text of the edited text with the extended vocabulary, and the vocabulary stays nonempty.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b2.hex_37.Def_DynApproxIdx_Main_NativeRejectedLiveStep

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRejectedLiveStep

theorem native_rejected_live_after_edit : NativeRejectedLiveStep.Spec := by sorry
end DynApproxIdx.Main
