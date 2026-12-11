-- Prove2me | Theorems.hex_94.hex_9f.Thm_DynApproxIdx_Main_native_prepare_partition_from_serialized_arm
-- name    : DynApproxIdx.Main.native_prepare_partition_from_serialized_arm
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:46:00.972567+00:00
-- url     : https://prove2.me/theorems/949fa2b9-2099-5eaf-8a32-6eb880090211
-- title:
--   Prepare random-side choices directly from a serialized fringe job
-- statement:
--   Starting from a serialized compact substring job, the physical word RAM loads its fields, builds the requests, and materializes their journaled bits. If the chosen bits agree with the job’s planned partition, the resulting machine state is ready for the native compression call.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Physical substring recompression and query-side cache lifetime.

import Definitions.hex_12.hex_62.Def_DynApproxIdx_Main_NativePrepareSerializedSidePlan

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePrepareSerializedSidePlan

theorem native_prepare_partition_from_serialized_arm : NativePrepareSerializedSidePlan.Spec := by sorry
end DynApproxIdx.Main
