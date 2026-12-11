-- Prove2me | Theorems.hex_4b.hex_7d.Thm_Mata2024_lemma4_2
-- name    : Mata2024.lemma4_2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:24:20.669854+00:00
-- url     : https://prove2.me/theorems/4b7dc099-63b0-5211-b6c5-a695f6e4a6b3
-- title:
--   Lemma 4.2: finite distance from every eligible barrier value
-- statement:
--   The true value differs from every eligible modulated barrier value by a uniformly bounded amount across nonnegative reserves and regimes.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 4.2 and Appendix A.5.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem lemma4_2 {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (b : E → ℝ) (hb : Barriers S b) :
  supDist (V S β) (Vb S β b) < ⊤ := by
  sorry

end Mata2024
