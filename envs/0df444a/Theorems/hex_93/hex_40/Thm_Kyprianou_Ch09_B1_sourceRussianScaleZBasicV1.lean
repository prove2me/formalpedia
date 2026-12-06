-- Prove2me | Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1
-- name    : Kyprianou.Ch09.B1.sourceRussianScaleZBasicV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:31:41.469506+00:00
-- url     : https://prove2.me/theorems/934065b5-dba6-5938-a46a-0f3040d308f9
-- title:
--   Continuity and lower bound of the source Z scale function
-- statement:
--   If W is continuous and nonnegative on the nonnegative half-line and q≥0, Z is continuous on the real line, identically one on nonpositive arguments, and everywhere at least one.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- The clipped scale primitive is continuous on the full line, is one
on negative arguments, and is at least one for nonnegative discount. -/

theorem Kyprianou.Ch09.B1.sourceRussianScaleZBasicV1 (q : ℝ) (W : ℝ → ℝ) (hq : 0 ≤ q)
    (hW : ContinuousOn W (Ici 0)) (hpos : ∀ u ≥ 0, 0 ≤ W u) :
    Continuous (scaleZ q W) ∧
      (∀ u ≤ 0, scaleZ q W u = 1) ∧ ∀ u, 1 ≤ scaleZ q W u := by sorry
