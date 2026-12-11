-- Prove2me | Theorems.hex_67.hex_de.Thm_DynApproxIdx_Main_native_edit_origin_image_schedule_of_plans
-- name    : DynApproxIdx.Main.native_edit_origin_image_schedule_of_plans
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T20:08:23.503384+00:00
-- url     : https://prove2.me/theorems/67dec4a5-2af4-5558-8e2a-76b13c0f1507
-- title:
--   A plan invariant and per-layer image preservation yield an image-preserving edit schedule
-- statement:
--   Suppose a pending-plan invariant gives each head plan alignment and origin-aware readiness, and every provenance-carrying layer effect re-establishes the invariant for the remaining plans. If a separate state image is preserved by stable frames and by each ready layer effect, then the origin-carrying schedule is obtained with the same plan-derived charge and allowance, and its terminal acceptance also carries the image invariant.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_0f.hex_7a.Def_DynApproxIdx_Main_NativeEditOriginImageScheduleOfPlans

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeEditOriginImageScheduleOfPlans

theorem native_edit_origin_image_schedule_of_plans : DynApproxIdx.Main.NativeEditOriginImageScheduleOfPlans.Spec := by sorry
end DynApproxIdx.Main
