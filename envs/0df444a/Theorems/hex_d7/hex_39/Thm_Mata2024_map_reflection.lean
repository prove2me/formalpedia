-- Prove2me | Theorems.hex_d7.hex_39.Thm_Mata2024_map_reflection
-- name    : Mata2024.map_reflection
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:21:54.282133+00:00
-- url     : https://prove2.me/theorems/d739a207-be52-5977-a855-0501eed6dc40
-- title:
--   Support: admissible reflected Markov additive policies
-- statement:
--   An eligible barrier in every regime defines an almost surely unique modulated reflection, which is admissible with finite expected discounted dividends and injections.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Section 4.3.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem map_reflection {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (b : E → ℝ) (hb : Barriers S b) (x : ℝ) (i : E) :
  IsSwitchBarrier S i b x (switchBarrier S i b x) ∧
    switchAdmissible S i x (switchBarrier S i b x) ∧
    switchNPV S i (switchBarrier S i b x).L < ⊤ ∧
    ∀ π : Policy Ω, IsSwitchBarrier S i b x π →
      ∀ᵐ ω ∂S.Pmap i, ∀ t, π.L t ω = (switchBarrier S i b x).L t ω ∧
        π.R t ω = (switchBarrier S i b x).R t ω := by
  sorry

end Mata2024
