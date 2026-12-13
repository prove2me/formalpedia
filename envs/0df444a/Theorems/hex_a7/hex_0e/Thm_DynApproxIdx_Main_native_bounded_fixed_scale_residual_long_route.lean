-- Prove2me | Theorems.hex_a7.hex_0e.Thm_DynApproxIdx_Main_native_bounded_fixed_scale_residual_long_route
-- name    : DynApproxIdx.Main.native_bounded_fixed_scale_residual_long_route
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T19:39:53.63173+00:00
-- url     : https://prove2.me/theorems/a70e9d65-cccd-5466-82bf-4b1eec6484e2
-- title:
--   Connect residual handler code to its long streaming branch
-- statement:
--   The installed bounded residual handler's fallback code contains the streaming long-route body at its exact PC, after accounting for the query-answer suffix appended to the RAM program.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM simulation; residual fallback branch wiring.

import Definitions.hex_e0.hex_03.Def_DynApproxIdx_Main_NativeBoundedFixedScaleResidualLongRoute
import Theorems.hex_01.hex_f5.Thm_DynApproxIdx_Main_native_bounded_fallback_long_route_at

namespace DynApproxIdx.Main
open DynApproxIdx.Main DynApproxIdx.Main.NativeBoundedFixedScaleResidualLongRoute DynApproxIdx.Main.NativeBoundedFixedScaleResidualHandler DynApproxIdx.Main.NativeBoundedFallbackQueryInput DynApproxIdx.Main.NativeBoundedFallbackQueryRAM DynApproxIdx.Main.NativeBoundedFallbackLongRouteCode DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_bounded_fixed_scale_residual_long_route : NativeBoundedFixedScaleResidualLongRoute.Spec := by sorry
end DynApproxIdx.Main
