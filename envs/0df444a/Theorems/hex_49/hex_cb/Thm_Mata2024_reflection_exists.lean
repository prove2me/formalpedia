-- Prove2me | Theorems.hex_49.hex_cb.Thm_Mata2024_reflection_exists
-- name    : Mata2024.reflection_exists
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T12:51:34.417561+00:00
-- url     : https://prove2.me/theorems/49cbd2ee-4700-5d59-aca3-c06746cba196
-- title:
--   Support: double reflection for the general Lévy driver
-- statement:
--   At every positive barrier, and at zero in bounded variation, the adapted right-continuous reflected policy exists and is almost surely unique at all times, including initial payments.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Section 2.3; Noba (2021), Section 3.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem reflection_exists {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (b x : ℝ) (hb : Eligible M b) :
  IsBarrier M b x (barrier M b x) ∧
    ∀ π : Policy Ω, IsBarrier M b x π →
      ∀ᵐ ω ∂P, ∀ t, π.L t ω = (barrier M b x).L t ω ∧
        π.R t ω = (barrier M b x).R t ω := by
  sorry

end Mata2024
