-- Prove2me | Theorems.hex_9b.hex_77.Thm_Mata2024_Bridges_switchTransitionWeightsSum
-- name    : Mata2024.Bridges.switchTransitionWeightsSum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:33:03.142648+00:00
-- url     : https://prove2.me/theorems/9b7742f4-58b3-5749-a513-e1476cac7fdf
-- title:
--   Switch Transition Weights Sum
-- statement:
--   Switch Transition Weights Sum. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.switchTransitionWeightsSum {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) :
    (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),ENNReal.ofReal (S.rate i j/exitRate S i)) = 1 := by sorry
