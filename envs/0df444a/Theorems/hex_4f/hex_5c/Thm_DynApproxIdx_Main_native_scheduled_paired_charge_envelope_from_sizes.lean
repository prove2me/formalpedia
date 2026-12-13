-- Prove2me | Theorems.hex_4f.hex_5c.Thm_DynApproxIdx_Main_native_scheduled_paired_charge_envelope_from_sizes
-- name    : DynApproxIdx.Main.native_scheduled_paired_charge_envelope_from_sizes
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T02:01:02.95512+00:00
-- url     : https://prove2.me/theorems/4f5c0f67-e6c4-5b95-acc1-5536c6b50615
-- title:
--   Old-side publications bound paired schedule charge from explicit new row sizes
-- statement:
--   The hierarchy-wide paired charge envelope follows from old-side readiness, old-side publication, the level transition, and an explicit bound on each scheduled new window's row count. The theorem does not assume new-side readiness or the capacity inequality it supports.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from old publication count and charge lemmas, plus explicit per-level size bounds for the dynamic approximate text index.

import Definitions.hex_ef.hex_64.Def_DynApproxIdx_Main_NativeScheduledPairedChargeEnvelopeFromSizes
import Theorems.hex_ce.hex_ee.Thm_DynApproxIdx_Main_native_ready_window_size
import Theorems.hex_a7.hex_dd.Thm_DynApproxIdx_Main_native_published_old_count
import Theorems.hex_42.hex_64.Thm_DynApproxIdx_Main_native_published_old_charge

namespace DynApproxIdx.Main
open OrderedNameTable NumericParsePass NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch NativeReadyWindowSize NativePublishedOldCount NativePublishedOldCharge NativeScheduledPairedChargeEnvelopeFromSizes

theorem native_scheduled_paired_charge_envelope_from_sizes :
    NativeScheduledPairedChargeEnvelopeFromSizes.Spec := by sorry
end DynApproxIdx.Main
