-- Prove2me | Theorems.hex_5c.hex_2b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_finitePowerNorm_convex
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.finitePowerNorm_convex
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T00:06:50.0899+00:00
-- url     : https://prove2.me/theorems/5c2b22dc-6a67-5869-b6ef-5e7fbdc43721
-- title:
--   Finite power norm is convex in its positive exponent
-- statement:
--   For any finite family v of real numbers, the public coordinate power norm p ↦ lpNorm p v is convex on p>0. The claim includes zero coordinates and the zero vector; there is no extra positivity assumption on v.
-- source:
--   Ezzeri Esa, source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/ExponentNorm.lean; Git blob 856f74d6b90a30a4de566d36be7210f1549faa28; SHA-256 97dd6a2ba561133de2d6be8dfad81297f1346d5484ffed761775775f9e3d2af1. Target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original mathematical type and project proof body retained under HlawkaDiagonal_v1; existing public lpNorm imported unchanged. Private proof-local backports follow the original Mathlib statements at dependency revision 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, as pinned by the project lake manifest: Analysis/MeanInequalitiesPow.lean and Analysis/MeanInequalities.lean. Original private proof-local lpNorm_nonneg helper from HlawkaSchatten/DiagonalConstruction/Basic.lean:28 at the same project commit, SHA-256 ec4411826c5a379860c837669dfdc824992441890981d0041a74680668140c4e; the exact generic public theorem was not found (O3 has a different Point d type).

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Mathlib.Analysis.MeanInequalitiesPow

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.finitePowerNorm_convex {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun p : ℝ => lpNorm p v) := by sorry
