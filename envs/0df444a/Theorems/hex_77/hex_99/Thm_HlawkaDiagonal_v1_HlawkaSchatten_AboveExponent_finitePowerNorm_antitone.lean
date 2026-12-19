-- Prove2me | Theorems.hex_77.hex_99.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_finitePowerNorm_antitone
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.finitePowerNorm_antitone
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T00:06:13.662355+00:00
-- url     : https://prove2.me/theorems/7799db32-ee47-5634-ad55-36a0eea36a7a
-- title:
--   Finite power norm is antitone in its positive exponent
-- statement:
--   For any finite family v of real numbers, the public coordinate power norm p ↦ lpNorm p v is antitone on p>0: if 0<p≤q, then lpNorm q v≤lpNorm p v.
-- source:
--   Ezzeri Esa, source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/ExponentNorm.lean; Git blob 856f74d6b90a30a4de566d36be7210f1549faa28; SHA-256 97dd6a2ba561133de2d6be8dfad81297f1346d5484ffed761775775f9e3d2af1. Target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original mathematical type and project proof body retained under HlawkaDiagonal_v1; existing public lpNorm imported unchanged. Private proof-local backports follow the original Mathlib statements at dependency revision 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, as pinned by the project lake manifest: Analysis/MeanInequalitiesPow.lean and Analysis/MeanInequalities.lean.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Mathlib.Analysis.MeanInequalitiesPow

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.finitePowerNorm_antitone {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    AntitoneOn (fun p : ℝ => lpNorm p v) (Set.Ioi 0) := by sorry
