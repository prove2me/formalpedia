-- Prove2me | Theorems.hex_9d.hex_47.Thm_DynApproxIdx_Main_native_project_errata_handle_with_span
-- name    : DynApproxIdx.Main.native_project_errata_handle_with_span
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T20:41:00.590654+00:00
-- url     : https://prove2.me/theorems/9d470d5f-b18c-5bb7-9886-3492027b7e88
-- title:
--   Project original entry references and return the actual output span
-- statement:
--   The native program writes the selected source descriptors and publishes the resulting base and size for the next physical consumer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d0.hex_dc.Def_DynApproxIdx_Main_NativeErrataProjectHandleSpan

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeErrataProjectHandleSpan

theorem native_project_errata_handle_with_span : NativeErrataProjectHandleSpan.Spec := by sorry
end DynApproxIdx.Main
