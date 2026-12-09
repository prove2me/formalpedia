-- Prove2me | Theorems.hex_65.hex_b1.Thm_DynApproxIdx_Main_native_local_parse_patch_emission
-- name    : DynApproxIdx.Main.native_local_parse_patch_emission
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:26:59.956754+00:00
-- url     : https://prove2.me/theorems/65b1fcb1-61e0-5af9-9808-a24efe070449
-- title:
--   Word-RAM local patch emission matches the abstract recompression update without expanding boundary runs
-- statement:
--   The physical routine takes a changed token fragment and its two optional neighboring descriptors. It writes the exact locally changed sequence specified by LocalParseSplice.emit, together with a canonical integer handle and the raw spelling width of each emitted parent. Work and permanent arena allocation are charged to the changed fragment and at most two representative tokens, regardless of either external run arity. The result includes a genuine physical trace on every coin stream, the preserved tapes, its updated persistent name dictionary, exact scratch range, and live-cell control at every prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, word-RAM implementation of bounded local recompression patches.

import Definitions.hex_6a.hex_d4.Def_DynApproxIdx_Main_NativePatchEmission

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePatchEmission

theorem native_local_parse_patch_emission : NativePatchEmissionSpec ∧ RawPatchEmissionSpec := by sorry
end DynApproxIdx.Main
