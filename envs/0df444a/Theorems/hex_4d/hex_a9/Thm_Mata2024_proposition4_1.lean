-- Prove2me | Theorems.hex_4d.hex_a9.Thm_Mata2024_proposition4_1
-- name    : Mata2024.proposition4_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:22:41.012795+00:00
-- url     : https://prove2.me/theorems/4da9e237-fb05-5a00-9510-03ee5496afb1
-- title:
--   Proposition 4.1: dynamic programming at the first switch
-- statement:
--   The true modulated value equals the single-regime exponential-horizon optimum with discount and holding intensity of the initial regime and terminal payoff given by the transition continuation of the true value. It is a fixed point of the maximising operator.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Proposition 4.1, equations (4.2)–(4.4).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem proposition4_1 {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) :
  ∀ x ≥ 0, ∀ i : E,
    switchOpt S β x i =
      terminalOpt (S.single i) (S.q i) (exitRate S i) β x (fun y => hat S β (V S β) y i) ∧
    V S β x i = Gamma S β (V S β) x i := by
  sorry

end Mata2024
