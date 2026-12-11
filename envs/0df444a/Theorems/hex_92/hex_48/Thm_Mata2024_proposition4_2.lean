-- Prove2me | Theorems.hex_92.hex_48.Thm_Mata2024_proposition4_2
-- name    : Mata2024.proposition4_2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:22:53.903503+00:00
-- url     : https://prove2.me/theorems/924819c2-5d6b-5502-b73d-28d12ce9484c
-- title:
--   Proposition 4.2: fixed policy evaluation
-- statement:
--   The value of any eligible modulated double-barrier policy is a fixed point of its single-step evaluation operator.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Proposition 4.2.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem proposition4_2 {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (b : E → ℝ) (hb : Barriers S b) :
  ∀ x ≥ 0, ∀ i, Vb S β b x i = Tb S β b (Vb S β b) x i := by
  sorry

end Mata2024
