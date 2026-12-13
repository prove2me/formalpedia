-- Prove2me | Theorems.hex_ac.hex_5c.Thm_DynApproxIdx_Main_native_good_scheduled_published_capacity
-- name    : DynApproxIdx.Main.native_good_scheduled_published_capacity
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T10:29:11.807304+00:00
-- url     : https://prove2.me/theorems/ac5c0081-e0f7-5b43-99f1-e9bffd43b09e
-- title:
--   Uniform scheduled old-publication capacity
-- statement:
--   Fix a level in a phase-adjusted rebuilding schedule. Assume its old and new window sizes obey the schedule bounds, its dictionary grows by packing the preceding old rows, and its plan uses the scheduled fallback bank. Then every old publication of that window, with any operational word count allowed by the published contract, leaves enough room before the old segment start for the next new-side table and parse allocation. The conclusion is uniform over the chosen old publication witness.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Old/new compiler window capacity lemma for Theorem 1.1.

import Definitions.hex_c0.hex_5c.Def_DynApproxIdx_Main_NativeGoodScheduledPublishedCapacity
import Theorems.hex_a7.hex_dd.Thm_DynApproxIdx_Main_native_published_old_count
import Theorems.hex_ce.hex_ee.Thm_DynApproxIdx_Main_native_ready_window_size
import Theorems.hex_78.hex_26.Thm_DynApproxIdx_Main_native_scheduled_single_charge_bound

namespace DynApproxIdx.Main
open NativeGoodScheduledPublishedCapacity NativeExecuteEditLayer NativeExecutePatchPair NativePublishedOldCount NativeReadyWindowSize NativeScheduledSingleChargeBound NativeGoodFallbackPatchBankWindow FixedScaleController NativeRunBoundaries NativeEnterRejectedMode NativeAdvanceEditPatchHeader NativeEmitParentPatch NativeNumericBatch OrderedNameTable NumericParsePass

theorem native_good_scheduled_published_capacity :
    NativeGoodScheduledPublishedCapacity.Spec := by sorry
end DynApproxIdx.Main
