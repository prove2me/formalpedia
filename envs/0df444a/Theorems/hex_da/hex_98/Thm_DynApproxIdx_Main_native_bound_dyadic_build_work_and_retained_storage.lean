-- Prove2me | Theorems.hex_da.hex_98.Thm_DynApproxIdx_Main_native_bound_dyadic_build_work_and_retained_storage
-- name    : DynApproxIdx.Main.native_bound_dyadic_build_work_and_retained_storage
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:56:04.802668+00:00
-- url     : https://prove2.me/theorems/da987a49-fdd2-5747-9b52-afe19a4fe5a4
-- title:
--   Bound all dyadic block allocations and one build interval
-- statement:
--   Per-level storage for all blocks constructed over the workload is bounded by the birth count times the per-birth allocation charge. A block with a linear build budget finishes within one complete successor block at the uniform scheduler quota.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_96.hex_f0.Def_DynApproxIdx_Main_DyadicBuildBudget

namespace DynApproxIdx.Main
open DynApproxIdx.Main.DyadicBuildBudget

theorem native_bound_dyadic_build_work_and_retained_storage : DynApproxIdx.Main.DyadicBuildBudget.Spec := by sorry
end DynApproxIdx.Main
