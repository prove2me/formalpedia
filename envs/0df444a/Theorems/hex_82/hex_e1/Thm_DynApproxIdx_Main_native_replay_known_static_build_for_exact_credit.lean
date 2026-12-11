-- Prove2me | Theorems.hex_82.hex_e1.Thm_DynApproxIdx_Main_native_replay_known_static_build_for_exact_credit
-- name    : DynApproxIdx.Main.native_replay_known_static_build_for_exact_credit
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T23:54:15.404475+00:00
-- url     : https://prove2.me/theorems/82e11754-ca3a-5c26-85bb-328d5f2c35fd
-- title:
--   Resume a verified static build for exactly its remaining credit
-- statement:
--   A physically paused static build runs the smaller of the available credit and the remaining verified source instructions. The returned state resumes the same ordinary word-RAM trace.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b1.hex_b3.Def_DynApproxIdx_Main_NativeRunKnownStaticBuild

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRunKnownStaticBuild

theorem native_replay_known_static_build_for_exact_credit : NativeRunKnownStaticBuild.Spec := by sorry
end DynApproxIdx.Main
