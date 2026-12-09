-- Prove2me | Theorems.hex_bb.hex_f0.Thm_Noba2021_finite_first_moment
-- name    : Noba2021.finite_first_moment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:29:00.214572+00:00
-- url     : https://prove2.me/theorems/bbf0ec07-4859-5d3e-b9ff-37d89670c9e2
-- title:
--   Assumption 2.1: finite first moment and path variation
-- statement:
--   Let $X$ have the specified Lévy triplet. The unit-time absolute first moment is finite exactly when the absolute first moment of jumps of magnitude at least one is finite. Paths have locally bounded variation almost surely exactly when the Gaussian variance is zero and the first absolute moment of small jumps is finite.
-- source:
--   Noba (2021), arXiv:1908.05906, Section 2.1, equations (2.2)–(2.3).

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem finite_first_moment {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) :
  (Integrable (M.X 1) P ↔ (∫⁻ z in {z : ℝ | 1 ≤ |z|}, ENNReal.ofReal |z| ∂M.ν) < ⊤) ∧
    (BV M ↔ ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t => M.X t ω) univ) := by
  sorry

end Noba2021
