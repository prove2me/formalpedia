-- Prove2me | Theorems.hex_65.hex_3e.Thm_Mata2024_barrier_cash_derivatives
-- name    : Mata2024.barrier_cash_derivatives
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:18:09.206381+00:00
-- url     : https://prove2.me/theorems/653e4a28-842c-58ca-bad8-8fccc2716b00
-- title:
--   Equations 2.13–2.14: regulator derivatives
-- statement:
--   At positive barriers the right derivatives of dividend and injection expectations have the common positive geometric-renewal denominator, with negative numerators given by the first upper payment transform and its product with the lower passage transform.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Equations (2.13)–(2.14).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem barrier_cash_derivatives {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (α b x : ℝ) (hα : 0 < α) (hb : 0 < b) :
  let den := 1 - nu M α b * nuX M α 0 b;
    0 < den ∧
    Tendsto (fun ε : ℝ => (VL M α x (b+ε)-VL M α x b)/ε) (𝓝[>] 0) (𝓝 (-nuX M α x b/den)) ∧
    Tendsto (fun ε : ℝ => (VR M α x (b+ε)-VR M α x b)/ε) (𝓝[>] 0) (𝓝 (-nuX M α x b*nu M α b/den)) := by
  sorry

end Mata2024
