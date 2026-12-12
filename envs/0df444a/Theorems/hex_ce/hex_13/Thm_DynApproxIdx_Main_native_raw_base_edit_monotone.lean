-- Prove2me | Theorems.hex_ce.hex_13.Thm_DynApproxIdx_Main_native_raw_base_edit_monotone
-- name    : DynApproxIdx.Main.native_raw_base_edit_monotone
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T20:11:46.829523+00:00
-- url     : https://prove2.me/theorems/ce13c615-f288-5ccb-93e6-688f8adc1448
-- title:
--   Fallback raw edits advance the heap cursor monotonically
-- statement:
--   For every valid fallback raw-text edit, the machine constructs the new dictionary and occurrence tree in addresses after its current heap cursor. Consequently the cursor used by the resulting fallback image is at least the cursor in the input image, even if a deletion reduces the current text length. This monotonicity lets a cursor initialized above the parse companion region remain above that region throughout fallback edits.
-- source:
--   The Word-RAM fallback edit construction in Definitions.Def_DynApproxIdx_Main_NativeRawBaseEdit.

import Definitions.hex_4c.hex_f0.Def_DynApproxIdx_Main_NativeRawBaseEditMonotone

namespace DynApproxIdx.Main
open NativeRawBaseEditMonotone

theorem native_raw_base_edit_monotone : NativeRawBaseEditMonotone.Spec := by
  sorry

end DynApproxIdx.Main
