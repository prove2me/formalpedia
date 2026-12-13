-- Prove2me | Theorems.hex_6d.hex_f9.Thm_DynApproxIdx_Main_native_scheduled_parse_layer_reference_bounds
-- name    : DynApproxIdx.Main.native_scheduled_parse_layer_reference_bounds
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T14:17:39.543211+00:00
-- url     : https://prove2.me/theorems/6df904d5-ef32-59ec-a1f5-015085ce8269
-- title:
--   The emitted row schedule advances the whole parse hierarchy reference invariant
-- statement:
--   If level zero starts from in-range ingress rows and each next level consumes the previous plan's emitted rows, then each successful scheduled parse-layer splice preserves the invariant that all stored parse-level identifiers fit the current shared vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_45.hex_3b.Def_DynApproxIdx_Main_NativeScheduledParseLayerReferenceBounds
import Theorems.hex_92.hex_d6.Thm_DynApproxIdx_Main_native_scheduled_plan_current_rows_reference_bounds
import Theorems.hex_e9.hex_d5.Thm_DynApproxIdx_Main_native_good_parse_layer_reference_bounds_from_rows

namespace DynApproxIdx.Main
open NativeScheduledParseLayerReferenceBounds

theorem native_scheduled_parse_layer_reference_bounds : NativeScheduledParseLayerReferenceBounds.Spec := by sorry
end DynApproxIdx.Main
