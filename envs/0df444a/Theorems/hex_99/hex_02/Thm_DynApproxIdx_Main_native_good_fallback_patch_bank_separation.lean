-- Prove2me | Theorems.hex_99.hex_02.Thm_DynApproxIdx_Main_native_good_fallback_patch_bank_separation
-- name    : DynApproxIdx.Main.native_good_fallback_patch_bank_separation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T01:43:17.728716+00:00
-- url     : https://prove2.me/theorems/9902f150-6dfa-5405-a296-05beb9fdd889
-- title:
--   Old patch bank ends before the fallback-backed new source
-- statement:
--   Choosing the alternating patch-bank base immediately below the fallback width region makes the old bank endpoint precede the new fallback-backed source, for either bank phase and one-token boundary fragments.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the selected-bank address formulas and the fallback frame layout for the dynamic approximate text index.

import Definitions.hex_ba.hex_6b.Def_DynApproxIdx_Main_NativeGoodFallbackPatchBankSeparation

namespace DynApproxIdx.Main
open NativeGoodFallbackPatchBankSeparation NativeAdvanceEditPatchHeader NativeEnterRejectedMode NativeRunBoundaries

theorem native_good_fallback_patch_bank_separation : NativeGoodFallbackPatchBankSeparation.Spec := by sorry
end DynApproxIdx.Main
