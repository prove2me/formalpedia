-- Prove2me | Theorems.hex_b3.hex_c3.Thm_Mata2024_Bridges_exitOccupationAtExpClock
-- name    : Mata2024.Bridges.exitOccupationAtExpClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:47:52.154971+00:00
-- url     : https://prove2.me/theorems/b3c3ebda-f535-5520-af62-ea74075a9786
-- title:
--   ExitOccupationAtExpClock
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.exitOccupationAtExpClock {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q b x : ℝ) (hq : 0<q) (f : ℝ→ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ a,‖f a‖≤C) (V : Ω×ℝ→ℝ) (hmV : Measurable V)
    (hV : ∀ᵐ ω ∂P, ∀ t,V (ω,t)=M.X t.toNNReal ω) :
    let T (ω : Ω) : ℝ≥0∞ := min (firstAbove (fun t w => x+M.X t w) b ω)
      (firstBelow (fun t w => x+M.X t w) 0 ω)
    let m (z : Ω×ℝ) := if (z.2.toNNReal:ℝ≥0∞)<T z.1 then (1:ℝ) else 0
    (∫ z,m z*f (x+V z) ∂P.prod (expMeasure q)) = q*exitOccupation M q b x f := by sorry
