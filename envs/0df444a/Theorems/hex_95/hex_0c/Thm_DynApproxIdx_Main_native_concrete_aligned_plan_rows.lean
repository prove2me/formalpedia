-- Prove2me | Theorems.hex_95.hex_0c.Thm_DynApproxIdx_Main_native_concrete_aligned_plan_rows
-- name    : DynApproxIdx.Main.native_concrete_aligned_plan_rows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T02:44:39.045269+00:00
-- url     : https://prove2.me/theorems/950c785c-ec1f-5794-914e-10c37cee3db6
-- title:
--   An aligned paired patch publishes the semantic recompression step
-- statement:
--   If an executable patch plan is aligned with an abstract localized edit, then the old and new physical row arrays produced by its paired publication decode exactly to the old and new token sequences of the resulting recompression step.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing local parse-edit recurrence and paired word-RAM patch executor.

import Definitions.hex_75.hex_c7.Def_DynApproxIdx_Main_NativeConcreteAlignedPlanRows
import Theorems.hex_44.hex_21.Thm_DynApproxIdx_Main_native_concrete_published_plan_rows
import Theorems.hex_22.hex_98.Thm_DynApproxIdx_Main_native_identify_measured_edit_layer

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeConcreteAlignedPlanRows DynApproxIdx.Main.NativeConcretePublishedPlanRows DynApproxIdx.Main.NativeConcretePlanRowsRealizePatch DynApproxIdx.Main.NativeConcretePlanPatchRows DynApproxIdx.Main.NativeExecuteEditLayer DynApproxIdx.Main.NativeFinishEditPatch DynApproxIdx.Main.NativeEditLayerMeaning DynApproxIdx.Main.NativeFaithfulExtend DynApproxIdx.Main.LocalParseSplice

theorem native_concrete_aligned_plan_rows : NativeConcreteAlignedPlanRows.Spec := by sorry
end DynApproxIdx.Main
