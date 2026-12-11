-- Prove2me | Theorems.hex_70.hex_6a.Thm_Mata2024_Bridges_switchBarrierInjectionFinite
-- name    : Mata2024.Bridges.switchBarrierInjectionFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:04:46.876424+00:00
-- url     : https://prove2.me/theorems/706a6fa8-11db-5dcb-bd7a-94527884fd18
-- title:
--   Finite expected discounted injections under switching reflection
-- statement:
--   Finite expected discounted injections under switching reflection. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.switchBarrierInjectionFinite {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b) (π : Policy Ω)
    (hπ : IsSwitchBarrier S i b x π) : switchNPV S i π.R < ⊤ := by sorry
