-- Prove2me | Theorems.hex_5e.hex_5c.Thm_DynApproxIdx_Main_native_enter_rejected_fixed_scale_mode
-- name    : DynApproxIdx.Main.native_enter_rejected_fixed_scale_mode
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T23:02:14.105077+00:00
-- url     : https://prove2.me/theorems/5e5cb24a-6bf2-5116-b9ad-d1d24a23e7b2
-- title:
--   Initialize the shared exact-fallback frame after rejecting the parse
-- statement:
--   The native transition reads the actual source root and scale and derives the fallback array and edit pointers from the existing inverse plane. Only the now inactive parser frame changes above the low registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeEnterRejectedMode

theorem native_enter_rejected_fixed_scale_mode : NativeEnterRejectedMode.Spec := by sorry
end DynApproxIdx.Main
