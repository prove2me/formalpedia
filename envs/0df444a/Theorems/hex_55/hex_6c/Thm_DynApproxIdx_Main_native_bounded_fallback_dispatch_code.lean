-- Prove2me | Theorems.hex_55.hex_6c.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_code
-- name    : DynApproxIdx.Main.native_bounded_fallback_dispatch_code
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T19:48:40.741315+00:00
-- url     : https://prove2.me/theorems/556c2030-ac0f-5cfb-bd7e-682a1b102476
-- title:
--   The fallback dispatcher contains both routes at the right offsets
-- statement:
--   The fallback query dispatcher first classifies the pattern length, then uses a bounded unsigned branch to select a streaming drain for oversized patterns or the bounded RAM query for short patterns. The generated program places each route at its exact machine-code offset and joins both routes at the supplied commit address.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query input and bounded-space handling for the fixed-scale index.

import Definitions.hex_61.hex_44.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchCode

namespace DynApproxIdx.Main
theorem native_bounded_fallback_dispatch_code : NativeBoundedFallbackDispatchCode.Spec := by sorry
end DynApproxIdx.Main
