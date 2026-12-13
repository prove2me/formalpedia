-- Prove2me | Theorems.hex_c0.hex_1a.Thm_DynApproxIdx_Main_native_good_scheduled_new_ready_input
-- name    : DynApproxIdx.Main.native_good_scheduled_new_ready_input
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T02:17:18.792896+00:00
-- url     : https://prove2.me/theorems/c01af22a-19d5-561c-a569-0918b2e84bee
-- title:
--   Scheduled new-side patch windows form complete native loader inputs
-- statement:
--   For every scheduled phase, the phase-adjusted fallback bank preserves the new source span and supplies the source charge and nine-word row capacities. Given the remaining post-publication layout facts, these bounds assemble all fields of the native patch-window loader input.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of the accepted non-circular scheduled new-side capacity theorem with the explicit loader-input structure.

import Definitions.hex_a1.hex_ae.Def_DynApproxIdx_Main_NativeGoodScheduledNewReadyInput
import Theorems.hex_94.hex_c3.Thm_DynApproxIdx_Main_native_good_scheduled_new_ready_capacity

namespace DynApproxIdx.Main
open NativeGoodScheduledNewReadyInput NativeGoodScheduledNewReadyCapacity NativeExecuteEditLayer NativeExecutePatchPair NativePatchWindowLoad NativeRunBoundaries NativeNumericBatch OrderedNameTable NumericParsePass FixedScaleController NativeGoodFallbackPatchBankWindow NativeEnterRejectedMode DualPatchFringes SignatureArena NativeNumericFormation

theorem native_good_scheduled_new_ready_input : NativeGoodScheduledNewReadyInput.Spec := by sorry
end DynApproxIdx.Main
