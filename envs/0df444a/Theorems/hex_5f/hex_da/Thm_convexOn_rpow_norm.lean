-- Prove2me | Theorems.hex_5f.hex_da.Thm_convexOn_rpow_norm
-- name    : convexOn_rpow_norm
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:25:00.189484+00:00
-- url     : https://prove2.me/theorems/5fda97d7-3199-51b0-9420-e0ac8dd45cf9
-- title:
--   convex On rpow norm
-- statement:
--   The source theorem `convexOn_rpow_norm` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Analysis.lean#L24-L42

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm



open MeasureTheory
open scoped ENNReal NNReal

attribute [simp] convex_empty
attribute [simp] convex_univ

theorem convexOn_rpow_norm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ p) := by sorry
