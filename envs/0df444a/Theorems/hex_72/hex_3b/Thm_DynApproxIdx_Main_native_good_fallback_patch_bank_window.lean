-- Prove2me | Theorems.hex_72.hex_3b.Thm_DynApproxIdx_Main_native_good_fallback_patch_bank_window
-- name    : DynApproxIdx.Main.native_good_fallback_patch_bank_window
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T01:48:00.340668+00:00
-- url     : https://prove2.me/theorems/723b79a1-1f1f-5ad9-8628-73c7e1f5728b
-- title:
--   Patch banks straddle the fallback-backed source with full new-side capacity
-- statement:
--   A phase-adjusted bank base places the old publication endpoint four words before the fallback middle and the new bank endpoint one parse scale beyond it. This gives both source separation and room for a 9-word-per-row new-side load, provided the narrow patch fits in the parse scale.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the patch bank address formulas and the fallback source layout for the dynamic approximate text index.

import Definitions.hex_98.hex_54.Def_DynApproxIdx_Main_NativeGoodFallbackPatchBankWindow

namespace DynApproxIdx.Main
open NativeGoodFallbackPatchBankWindow NativeAdvanceEditPatchHeader NativeEnterRejectedMode NativeRunBoundaries

theorem native_good_fallback_patch_bank_window : NativeGoodFallbackPatchBankWindow.Spec := by sorry
end DynApproxIdx.Main
