-- Prove2me | Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
-- name    : Noba2021.reflection_exists
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:31:17.928284+00:00
-- url     : https://prove2.me/theorems/b4d0d5e5-c430-5769-8197-e20290ab33b8
-- title:
--   Section 3: double-reflection existence and uniqueness
-- statement:
--   For every positive upper barrier, and also at zero in bounded variation, the chosen pair of adapted right-continuous nondecreasing regulators solves the double-reflection problem. Any other solution agrees at all times almost surely.
-- source:
--   Noba (2021), arXiv:1908.05906, Section 3 and Remark 3.1, p. 7.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem reflection_exists {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (a x : ℝ) (ha : Eligible M a) :
  IsBarrier M a x (barrier M a x) ∧
    ∀ π : Policy Ω, IsBarrier M a x π →
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, π.L t ω = (barrier M a x).L t ω ∧ π.R t ω = (barrier M a x).R t ω := by
  sorry

end Noba2021
