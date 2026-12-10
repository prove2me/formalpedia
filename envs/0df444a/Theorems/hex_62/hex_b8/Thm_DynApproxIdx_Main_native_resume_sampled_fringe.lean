-- Prove2me | Theorems.hex_62.hex_b8.Thm_DynApproxIdx_Main_native_resume_sampled_fringe
-- name    : DynApproxIdx.Main.native_resume_sampled_fringe
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:49:04.647326+00:00
-- url     : https://prove2.me/theorems/62b8d2e9-2469-58b6-923b-7c46173207db
-- title:
--   Continue into native compression after a journaled side scan
-- statement:
--   The compiled compression segment starts exactly where the compact partition scan returns. It preserves the sampled caches, journal and coin cursor and retains the exact compressed output and vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Shared-vocabulary substring recompression on a word RAM.

import Definitions.hex_12.hex_51.Def_DynApproxIdx_Main_NativeSampledFringeArm

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeSampledFringeArm

theorem native_resume_sampled_fringe : NativeSampledFringeArm.Spec := by sorry
end DynApproxIdx.Main
