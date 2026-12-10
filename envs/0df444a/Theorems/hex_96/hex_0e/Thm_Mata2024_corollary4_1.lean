-- Prove2me | Theorems.hex_96.hex_0e.Thm_Mata2024_corollary4_1
-- name    : Mata2024.corollary4_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:23:08.050313+00:00
-- url     : https://prove2.me/theorems/960eff41-d4d7-5bfc-a4db-08cefd198819
-- title:
--   Corollary 4.1: contraction for fixed barriers
-- statement:
--   The maximum expected discount at the next switch lies strictly between zero and one. Every eligible fixed-barrier evaluation operator contracts finite uniform differences by at most this factor.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Corollary 4.1, equation (4.7).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem corollary4_1 {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) :
  0 < K S ∧ K S < 1 ∧
    ∀ (b : E → ℝ) (f h : ℝ → E → ℝ), Barriers S b → Bspace f → Bspace h →
      supDist f h < ⊤ →
      supDist (Tb S β b f) (Tb S β b h) ≤ ENNReal.ofReal (K S)*supDist f h := by
  sorry

end Mata2024
