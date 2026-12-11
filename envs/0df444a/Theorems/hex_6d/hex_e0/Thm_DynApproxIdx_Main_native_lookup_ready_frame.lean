-- Prove2me | Theorems.hex_6d.hex_e0.Thm_DynApproxIdx_Main_native_lookup_ready_frame
-- name    : DynApproxIdx.Main.native_lookup_ready_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:03:08.416114+00:00
-- url     : https://prove2.me/theorems/6de0113e-219b-59e8-b931-364cc27fe251
-- title:
--   Lookup readiness of a parse level survives changes away from its companion records
-- statement:
--   In a healthy measured arena, the lookup readiness of a level's dictionary root reads only the root pointer and the 32-word companion records of placed records; any memory that agrees with these keeps the root ready for lookup.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_ca.hex_cb.Def_DynApproxIdx_Main_NativeLookupReadyFrame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeLookupReadyFrame

theorem native_lookup_ready_frame : NativeLookupReadyFrame.Spec := by sorry
end DynApproxIdx.Main
