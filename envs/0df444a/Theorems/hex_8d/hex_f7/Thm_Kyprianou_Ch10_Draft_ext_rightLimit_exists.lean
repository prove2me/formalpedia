-- Prove2me | Theorems.hex_8d.hex_f7.Thm_Kyprianou_Ch10_Draft_ext_rightLimit_exists
-- name    : Kyprianou.Ch10.Draft.ext_rightLimit_exists
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:46:17.743204+00:00
-- url     : https://prove2.me/theorems/8df75239-61f5-5a5a-a0dd-902aaecff3c7
-- title:
--   C1 — rational right-limit exists on cadlag skeletons
-- statement:
--   For a rational skeleton that extends to a cadlag function, the values along the fixed rational sequence tending to $t$ from above converge in $\mathbb{R}_{\ge 0}^\infty$.
-- source:
--   Ch10 BUILD 6, R1 Lean build (SCOPE.md Blocks C/D; spike Lemma 1, lamperti-r1r2/r1-spike/VERDICT.md §3)

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_31.hex_f5.Def_Kyprianou_Ch10_Draft_SkeletonExt
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical

theorem Kyprianou.Ch10.Draft.ext_rightLimit_exists (a : ℚ≥0 → Kyprianou.Ch10.Mass) (ha : Kyprianou.Ch10.Draft.cadlagSkeleton a) (t : Kyprianou.Ch10.Time) :
    ∃ L : Kyprianou.Ch10.Mass, Tendsto (fun n => a (Kyprianou.Ch10.Draft.ratSeq t n)) atTop (𝓝 L) := by sorry
