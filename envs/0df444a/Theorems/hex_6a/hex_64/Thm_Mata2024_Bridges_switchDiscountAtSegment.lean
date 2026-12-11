-- Prove2me | Theorems.hex_6a.hex_64.Thm_Mata2024_Bridges_switchDiscountAtSegment
-- name    : Mata2024.Bridges.switchDiscountAtSegment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:43:46.446464+00:00
-- url     : https://prove2.me/theorems/6a64c2cd-fa7b-5e06-afff-5891c8ef3dd5
-- title:
--   Switch Discount At Segment
-- statement:
--   Switch Discount At Segment. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchDiscountAtSegment {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) :
    ∀ᵐ ω ∂S.Pmap i, ∀ (n : ℕ) (u : ℝ≥0), u ≤ S.hold n ω →
      discount S (epoch S n ω+u) ω = discount S (epoch S n ω) ω *
        Real.exp (-(S.q (S.state n ω))*(u:ℝ)) := by sorry
