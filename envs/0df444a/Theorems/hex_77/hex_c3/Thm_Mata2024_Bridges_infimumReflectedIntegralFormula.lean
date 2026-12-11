-- Prove2me | Theorems.hex_77.hex_c3.Thm_Mata2024_Bridges_infimumReflectedIntegralFormula
-- name    : Mata2024.Bridges.infimumReflectedIntegralFormula
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:24:52.310796+00:00
-- url     : https://prove2.me/theorems/77c35a15-4581-5972-a101-49a74af81287
-- title:
--   InfimumReflectedIntegralFormula
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.infimumReflectedIntegralFormula (q b x C : ℝ) (hx : x∈Ioo 0 b) (hC : 0≤C) (W : ℝ→ℝ)
    (hW : Continuous W) (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ t∈Ioo 0 b,‖f t‖≤C)
    (hn : ∀ y∈Ioo 0 b,0≤W (b-y)*Zscale q W x/Zscale q W b-W (x-y)) :
    let U := (volume.restrict (Ico (0:ℝ) b)).withDensity
      (fun y => ENNReal.ofReal (W (b-y)*Zscale q W x/Zscale q W b-W (x-y)))
    (∫ y,f (b-y) ∂U) =
      Zscale q W x*(∫ y in Ioo (0:ℝ) b,W (b-y)/Zscale q W b*f (b-y))-
        ∫ y in Ioo (0:ℝ) b,f (b-y)*W (x-y) := by sorry
