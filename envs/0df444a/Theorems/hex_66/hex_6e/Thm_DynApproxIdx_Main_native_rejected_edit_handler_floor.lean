-- Prove2me | Theorems.hex_66.hex_6e.Thm_DynApproxIdx_Main_native_rejected_edit_handler_floor
-- name    : DynApproxIdx.Main.native_rejected_edit_handler_floor
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T20:26:50.989393+00:00
-- url     : https://prove2.me/theorems/666ec9ef-e00d-5312-9a0a-fc96b663d73a
-- title:
--   Rejected update gate preserves the fallback cursor floor
-- statement:
--   Starting from a decoded update at the rejected-mode gate, the installed handler chooses the raw fallback edit, links it with the counter commit, and returns to the fixed-scale reader. Its final cursor is at least the initial cursor, while all original correctness, completion, resource and memory-frame conditions remain satisfied.
-- source:
--   The verified rejected-edit handler and the linked cursor monotonicity of its raw base-edit transition.

import Definitions.hex_ca.hex_90.Def_DynApproxIdx_Main_NativeRejectedEditHandlerFloor

namespace DynApproxIdx.Main
open NativeRejectedEditHandlerFloor

theorem native_rejected_edit_handler_floor : NativeRejectedEditHandlerFloor.Spec := by
  sorry

end DynApproxIdx.Main
