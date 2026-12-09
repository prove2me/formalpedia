-- Prove2me | Theorems.hex_7e.hex_34.Thm_Noba2021_generator_continuous
-- name    : Noba2021.generator_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:30:30.908856+00:00
-- url     : https://prove2.me/theorems/7e34aca7-74ce-5ced-9568-a682094e8d24
-- title:
--   Remark 2.5: continuity of the jump integral
-- statement:
--   The uncompensated jump integral in bounded variation and the compensated jump integral in unbounded variation are continuous on positive reserves under the indicated linear-growth and density assumptions.
-- source:
--   Noba (2021), arXiv:1908.05906, Remark 2.5, p. 6.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem generator_continuous {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (f d e : ℝ → ℝ) (h : Cline1 f d) (h2 : ¬ BV M → Cline2 f d e) :
  (BV M → ContinuousOn (fun x => ∫ z, f (x+z)-f x ∂M.ν) (Ioi 0)) ∧
    (¬ BV M → ContinuousOn (fun x => ∫ z, jumpIntegrand f d x z ∂M.ν) (Ioi 0)) := by
  sorry

end Noba2021
