-- Prove2me | Theorems.hex_6b.hex_54.Thm_Mata2024_Bridges_regimeDiscountContractionFactor
-- name    : Mata2024.Bridges.regimeDiscountContractionFactor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:09:14.82817+00:00
-- url     : https://prove2.me/theorems/6b54248d-2135-59a8-9ca5-9d76af4ffc0a
-- title:
--   The regime discount factor lies strictly between zero and one
-- statement:
--   In a nonempty finite switching model with positive discount and exit rates, the maximum ratio of the exit rate to the sum of exit and discount rates is strictly between zero and one.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib.Order.ConditionallyCompleteLattice.Finset
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.regimeDiscountContractionFactor {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) :
    0 < K S ∧ K S < 1 := by sorry
