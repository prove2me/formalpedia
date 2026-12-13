-- Prove2me | Theorems.hex_c2.hex_b1.Thm_DynApproxIdx_Main_native_good_scheduled_window_separation
-- name    : DynApproxIdx.Main.native_good_scheduled_window_separation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T11:09:48.543639+00:00
-- url     : https://prove2.me/theorems/c2b11a2f-9855-5e4f-8efd-c2a7a50bda34
-- title:
--   Scheduled old and new window separation
-- statement:
--   For every level in the phase-adjusted fallback-bank schedule, assume the plan uses the scheduled arena, pass, and bank, its new midpoint equals the fallback midpoint, and its lower edge has at most one token. Then the old window's limit is no greater than the new window's source.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Old/new compiler window geometry for Theorem 1.1.

import Definitions.hex_8b.hex_7a.Def_DynApproxIdx_Main_NativeGoodScheduledWindowSeparation

namespace DynApproxIdx.Main
open NativeGoodScheduledWindowSeparation NativeExecuteEditLayer NativeExecutePatchPair NativeGoodFallbackPatchBankWindow FixedScaleController NativeRunBoundaries NativeAdvanceEditPatchHeader NativeEmitParentPatch NativeEnterRejectedMode

theorem native_good_scheduled_window_separation :
    NativeGoodScheduledWindowSeparation.Spec := by sorry
end DynApproxIdx.Main
