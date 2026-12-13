-- Prove2me | Theorems.hex_82.hex_4c.Thm_DynApproxIdx_Main_native_good_plan_ready_new_window_geometry
-- name    : DynApproxIdx.Main.native_good_plan_ready_new_window_geometry
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T01:51:43.349795+00:00
-- url     : https://prove2.me/theorems/824c08b0-4e62-5fec-b865-e88c7a7efef6
-- title:
--   A fallback-backed plan has a readable new patch window
-- statement:
--   For a plan using the phase-adjusted fallback-centered bank and an exact fallback middle coordinate, the prepared new-window span survives old publication. The old bank endpoint precedes the source and the new bank has enough room for the loader's 9-word-per-row capacity requirement.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of the fallback patch-bank window and prepared-span transport lemmas for the dynamic approximate text index.

import Definitions.hex_64.hex_7d.Def_DynApproxIdx_Main_NativeGoodPlanReadyNewWindowGeometry
import Theorems.hex_72.hex_3b.Thm_DynApproxIdx_Main_native_good_fallback_patch_bank_window
import Theorems.hex_6f.hex_ef.Thm_DynApproxIdx_Main_native_good_prepared_new_span_after_old_separated

namespace DynApproxIdx.Main
open NativeGoodPlanReadyNewWindowGeometry NativeExecuteEditLayer NativeExecutePatchPair NativePatchWindowLoad NativeGoodFallbackPatchBankWindow NativeGoodPreparedNewSpanAfterOldSeparated NativeAdvanceEditPatchHeader NativeRunBoundaries DualPatchFringes NativeEnterRejectedMode SignatureArena

theorem native_good_plan_ready_new_window_geometry : NativeGoodPlanReadyNewWindowGeometry.Spec := by sorry
end DynApproxIdx.Main
