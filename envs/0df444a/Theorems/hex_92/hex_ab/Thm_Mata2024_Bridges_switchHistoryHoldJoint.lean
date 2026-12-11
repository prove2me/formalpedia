-- Prove2me | Theorems.hex_92.hex_ab.Thm_Mata2024_Bridges_switchHistoryHoldJoint
-- name    : Mata2024.Bridges.switchHistoryHoldJoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:41:02.363651+00:00
-- url     : https://prove2.me/theorems/92ab8bfb-2681-5168-ad46-d225defffa0c
-- title:
--   Joint law of the history and each holding time on a transition
-- statement:
--   Check measurable rectangles using the conditional holding-time law. The joint law is a product after restricting to the current and next states.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.switchHistoryHoldJoint {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j l : E) (hjl : j ≠ l) (n : ℕ) :
    let P := S.Pmap i
    let B : Set Ω := {ω | S.state n ω = j}
    let C : Set Ω := {ω | S.state (n+1) ω = l}
    let c := ENNReal.ofReal (S.rate j l / exitRate S j)
    (P.restrict (B∩C)).map (fun ω => (chainHistory S n ω,(S.hold n ω : ℝ))) =
      ((c • ((P.restrict B).map (chainHistory S n))).prod (expMeasure (exitRate S j))) := by sorry
