-- Prove2me | Theorems.hex_da.hex_f0.Thm_Noba2021_reserve_perturbation
-- name    : Noba2021.reserve_perturbation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:34:00.578319+00:00
-- url     : https://prove2.me/theorems/daf0763f-92b2-5267-b3b1-06e196af3240
-- title:
--   Appendix C: comparison of initial reserves
-- statement:
--   At a fixed positive barrier, increasing the initial reserve by a nonnegative amount while staying within the barriers increases the dividend regulator and decreases the injection regulator by nondecreasing amounts bounded by that initial perturbation. The reserve difference is also between zero and the perturbation.
-- source:
--   Noba (2021), arXiv:1908.05906, Appendix C, equations (C.1)–(C.20).

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem reserve_perturbation {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (a x ε : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (he : 0 ≤ ε) (hxe : x+ε ≤ a) :
  let π := barrier M a x;
    let ρ := barrier M a (x+ε);
    ∀ᵐ ω ∂P,
      Monotone (fun t => ρ.L t ω - π.L t ω) ∧ Monotone (fun t => π.R t ω - ρ.R t ω) ∧
      ∀ t : ℝ≥0, ρ.L t ω - π.L t ω ∈ Icc 0 ε ∧ π.R t ω - ρ.R t ω ∈ Icc 0 ε ∧
        reserve M (x+ε) ρ t ω - reserve M x π t ω ∈ Icc 0 ε := by
  sorry

end Noba2021
