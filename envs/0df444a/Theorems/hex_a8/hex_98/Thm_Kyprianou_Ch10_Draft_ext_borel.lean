-- Prove2me | Theorems.hex_a8.hex_98.Thm_Kyprianou_Ch10_Draft_ext_borel
-- name    : Kyprianou.Ch10.Draft.ext_borel
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:46:17.138275+00:00
-- url     : https://prove2.me/theorems/a8981f1c-42ba-5a14-a81f-7d8fc8b49122
-- title:
--   C2 — extension map is Borel and agrees with the cadlag extension
-- statement:
--   The extension map defined as the liminf along the fixed rational sequence is Borel measurable everywhere, and on a cadlag skeleton it equals the value of the cadlag extension at $t$.
-- source:
--   Ch10 BUILD 6, R1 Lean build (SCOPE.md Blocks C/D; spike Lemma 1, lamperti-r1r2/r1-spike/VERDICT.md §3)

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_31.hex_f5.Def_Kyprianou_Ch10_Draft_SkeletonExt
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical

theorem Kyprianou.Ch10.Draft.ext_borel (t : Kyprianou.Ch10.Time) :
    Measurable (Kyprianou.Ch10.Draft.ext t) ∧ ∀ (a : ℚ≥0 → Kyprianou.Ch10.Mass), Kyprianou.Ch10.Draft.cadlagSkeleton a → ∀ g : Kyprianou.Ch10.Time → Kyprianou.Ch10.Mass,
      ProbabilityTheory.IsCadlag g → (∀ q : ℚ≥0, g q = a q) → Kyprianou.Ch10.Draft.ext t a = g t := by sorry
