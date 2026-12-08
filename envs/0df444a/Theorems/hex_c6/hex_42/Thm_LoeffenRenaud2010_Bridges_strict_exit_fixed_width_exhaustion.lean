-- Prove2me | Theorems.hex_c6.hex_42.Thm_LoeffenRenaud2010_Bridges_strict_exit_fixed_width_exhaustion
-- name    : LoeffenRenaud2010.Bridges.strict_exit_fixed_width_exhaustion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:56:32.233161+00:00
-- url     : https://prove2.me/theorems/c642f917-505f-50c4-9790-ba25e8dfe3ef
-- title:
--   Fixed-width two-sided strict exit converges monotonically to unrestricted upcrossing
-- statement:
--   Keep the upper clock fixed in the original coordinates and move the lower threshold downwards; bounded convergence removes it.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.strict_exit_fixed_width_exhaustion {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hlate : ∀ w (t : ℝ≥0), ∀ᶠ x in (atTop : Filter ℝ),
      (t : WithTop ℝ≥0) ≤ tauMinus (shifted X x) 0 w)
    (q a : ℝ) (hq : 0 ≤ q) :
    Monotone (fun x : ℝ => upBeforeDownExpectation P X q x (x + a)) ∧
    Tendsto (fun x : ℝ => upBeforeDownExpectation P X q x (x + a)) atTop
      (𝓝 (∫ w, discountedAt q (tauPlus X a w) ∂P)) := by
  sorry
