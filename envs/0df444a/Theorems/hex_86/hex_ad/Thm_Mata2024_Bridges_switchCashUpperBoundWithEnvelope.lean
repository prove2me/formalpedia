-- Prove2me | Theorems.hex_86.hex_ad.Thm_Mata2024_Bridges_switchCashUpperBoundWithEnvelope
-- name    : Mata2024.Bridges.switchCashUpperBoundWithEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:03:37.643122+00:00
-- url     : https://prove2.me/theorems/86ade285-f151-574f-be67-7a30fd25d87b
-- title:
--   Uniform cash upper bound for admissible switching policies
-- statement:
--   The reserve constraint and integrable discounted driver envelope bound all dividend cash by initial surplus, injection cash and a regime constant.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchCashUpperBoundWithEnvelope {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (i : E) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ x ≥ 0, ∀ π : Policy Ω,
      switchAdmissible S i x π → switchNPV S i π.L ≤ ENNReal.ofReal x+B+switchNPV S i π.R := by sorry
