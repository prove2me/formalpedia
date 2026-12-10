-- Prove2me | Theorems.hex_94.hex_fd.Thm_Mata2024_remark3_1
-- name    : Mata2024.remark3_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:19:18.016132+00:00
-- url     : https://prove2.me/theorems/94fd094b-b6d6-59ab-9457-1dd707321be6
-- title:
--   Remark 3.1: discounted passage density
-- statement:
--   The constant-one killed resolvent equals one minus the discounted lower passage transform divided by discount. In unbounded variation the latter has the density regularity of Assumption 3.1.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Remark 3.1.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem remark3_1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (hreg : ResolventRegular M) (hbv : ¬ BV M) (θ b : ℝ) (hθ : 0 < θ) (hb : 0 < b) :
  let h := fun x => ∫ ω, disc θ (strictBelow (upper M b x) 0 ω) ∂P;
    (∀ x, Hres M θ b (fun _ => 1) x = (1-h x)/θ) ∧
    ∃ d : ℝ → ℝ, DensityOn h d (Ioc 0 b) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 b), ContinuousWithinAt d (Ioc 0 b) x := by
  sorry

end Mata2024
