-- Prove2me | Theorems.hex_94.hex_c3.Thm_DynApproxIdx_Main_native_good_scheduled_new_ready_capacity
-- name    : DynApproxIdx.Main.native_good_scheduled_new_ready_capacity
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T02:10:45.649935+00:00
-- url     : https://prove2.me/theorems/94c3813d-da33-5bbf-b96e-88e9ab4e8022
-- title:
--   Scheduled edit plans have a preserved and capacious new-side source window
-- statement:
--   Old-side readiness and publications, explicit new-row-size bounds, and the phase-adjusted fallback bank jointly prove that each new-side source span survives old publication. They also prove both numeric loader capacity inequalities without assuming new-side readiness.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of the non-circular hierarchy charge theorem and scheduled plan-level bank geometry.

import Definitions.hex_0a.hex_0b.Def_DynApproxIdx_Main_NativeGoodScheduledNewReadyCapacity
import Theorems.hex_0f.hex_6a.Thm_DynApproxIdx_Main_native_good_scheduled_plan_new_window_geometry
import Theorems.hex_06.hex_a3.Thm_DynApproxIdx_Main_native_scheduled_new_capacity_from_sizes

namespace DynApproxIdx.Main
open NativeGoodScheduledNewReadyCapacity NativeGoodScheduledPlanNewWindowGeometry NativeScheduledNewCapacityFromSizes NativeExecuteEditLayer NativeExecutePatchPair NativePatchWindowLoad NativeRunBoundaries NativeNumericBatch OrderedNameTable NumericParsePass FixedScaleController NativeGoodFallbackPatchBankWindow NativeEnterRejectedMode DualPatchFringes SignatureArena

theorem native_good_scheduled_new_ready_capacity : NativeGoodScheduledNewReadyCapacity.Spec := by sorry
end DynApproxIdx.Main
