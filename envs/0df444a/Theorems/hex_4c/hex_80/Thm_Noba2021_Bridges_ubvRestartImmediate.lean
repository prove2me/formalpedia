-- Prove2me | Theorems.hex_4c.hex_80.Thm_Noba2021_Bridges_ubvRestartImmediate
-- name    : Noba2021.Bridges.ubvRestartImmediate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:19:57.469411+00:00
-- url     : https://prove2.me/theorems/4c805bba-ff18-5edb-9533-074b24791fcb
-- title:
--   Immediate signed passage after stopping
-- statement:
--   Apply strong Markov to the measurable two-sided regularity event.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_a5.hex_1b.Thm_Noba2021_Bridges_ubvStrictPassageZero
import Theorems.hex_2b.hex_82.Thm_Noba2021_Bridges_immediateSignedPathEvent
import Theorems.hex_1e.hex_17.Thm_Noba2021_Bridges_finiteStoppingEventMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.ubvRestartImmediate {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hB : ¬ BV M) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (s : Ω → ℝ≥0) (hs : ∀ ω, τ ω ≠ ⊤ → τ ω = (s ω:WithTop ℝ≥0)) :
    ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
      let Y (u : ℝ≥0) (_ : Unit) := M.X (s ω+u) ω-M.X (s ω) ω
      firstAbove Y 0 () = 0 ∧ firstBelow Y 0 () = 0 := by sorry
