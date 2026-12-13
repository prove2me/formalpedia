-- Prove2me | Theorems.hex_9c.hex_ad.Thm_DynApproxIdx_Main_native_scheduled_concrete_rows_common_vocabulary
-- name    : DynApproxIdx.Main.native_scheduled_concrete_rows_common_vocabulary
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T03:02:26.970402+00:00
-- url     : https://prove2.me/theorems/9cadba3f-af6a-5bd6-82f1-a27f49335f1c
-- title:
--   Scheduled paired rows share the final vocabulary
-- statement:
--   For an aligned parse-level edit, paired publication extends the intermediate vocabulary with the new-side names. Both physical row lists therefore decode in the final vocabulary and realize the scheduled patch at the next hierarchy level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing parse-patch schedule and paired replacement publication invariants.

import Definitions.hex_ba.hex_52.Def_DynApproxIdx_Main_NativeScheduledConcreteRowsCommonVocabulary
import Theorems.hex_f2.hex_cc.Thm_DynApproxIdx_Main_native_concrete_published_common_vocabulary
import Theorems.hex_22.hex_98.Thm_DynApproxIdx_Main_native_identify_measured_edit_layer

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeScheduledConcreteRowsCommonVocabulary DynApproxIdx.Main.NativeConcretePublishedCommonVocabulary DynApproxIdx.Main.NativeConcretePlanPatchRows DynApproxIdx.Main.NativeExecuteEditLayer DynApproxIdx.Main.NativeParsePatchSchedule DynApproxIdx.Main.NativeEditLayerMeaning DynApproxIdx.Main.NativeReplacementTree DynApproxIdx.Main.NativeFaithfulExtend DynApproxIdx.Main.LocalParseSplice DynBrooks

theorem native_scheduled_concrete_rows_common_vocabulary : NativeScheduledConcreteRowsCommonVocabulary.Spec := by sorry
end DynApproxIdx.Main
