-- Prove2me | Theorems.hex_51.hex_48.Thm_DynApproxIdx_Main_native_good_text_raw_patch
-- name    : DynApproxIdx.Main.native_good_text_raw_patch
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T08:34:09.702023+00:00
-- url     : https://prove2.me/theorems/51488b6b-cccb-5522-a3f1-6fe043738a18
-- title:
--   Connect the semantic parse image to the prepared text edit
-- statement:
--   For a state whose parse hierarchy represents the current text, level zero decodes exactly to that text. If an edit has been prepared by the ordinary raw ingress, its localized patch carries this old text to the edited text. This identifies the concrete source and destination strings for the first parse repair.
-- source:
--   Dynamic Approximate Text Indexing, parse representation and local edit updates.

import Definitions.hex_b4.hex_b6.Def_DynApproxIdx_Main_NativeGoodTextRawPatch

namespace DynApproxIdx.Main

theorem native_good_text_raw_patch : NativeGoodTextRawPatch.Spec := by sorry

end DynApproxIdx.Main
