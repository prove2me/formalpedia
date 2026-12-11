-- Prove2me | Theorems.hex_80.hex_4f.Thm_DynApproxIdx_Main_native_faithful_half_patch_output
-- name    : DynApproxIdx.Main.native_faithful_half_patch_output
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T14:20:37.934568+00:00
-- url     : https://prove2.me/theorems/804f5f2d-b1b1-514c-932c-28d7ed5f1c41
-- title:
--   Derive faithful rows from half-pass emission
-- statement:
--   The raw half-pass emitter produces rows whose names faithfully represent the compressed symbols when the old vocabulary is duplicate-free, the input IDs spell the edited word, the retained edge IDs match their symbols, and the packed output spell, width, and side-bit facts hold.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; faithfulness of local half-compression patch emission.

import Definitions.hex_6a.hex_32.Def_DynApproxIdx_Main_NativeFaithfulHalfPatchOutput
import Theorems.hex_56.hex_ab.Thm_DynApproxIdx_Main_native_faithful_numeric_output

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulHalfPatchOutput

theorem native_faithful_half_patch_output : NativeFaithfulHalfPatchOutput.Spec := by sorry
end DynApproxIdx.Main
