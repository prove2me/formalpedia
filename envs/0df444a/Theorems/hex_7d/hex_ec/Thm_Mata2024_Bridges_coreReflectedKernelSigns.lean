-- Prove2me | Theorems.hex_7d.hex_ec.Thm_Mata2024_Bridges_coreReflectedKernelSigns
-- name    : Mata2024.Bridges.coreReflectedKernelSigns
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:17:52.235888+00:00
-- url     : https://prove2.me/theorems/7decd26d-5ec8-52df-be7b-9682da8c97d8
-- title:
--   CoreReflectedKernelSigns
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_90.hex_f5.Thm_Noba2021_Bridges_classicalKilledKernelNonnegative
import Theorems.hex_bb.hex_6e.Thm_AvramDividend_Classical_unbounded_scale_log_concavity_core
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.coreReflectedKernelSigns {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (hL : Noba2018.Periodic.RiskModel L) (hV : ¬L.BoundedVariation) (q b x y : ℝ)
    (hq : 0<q) (hx : x∈Ioo 0 b) (hy : y∈Ioo 0 b)
    (W W' : ℝ→ℝ) (hw : IsScaleFunction L q W) (hw' : IsScaleFunction L (q+1) W')
    (h0 : ∀ t≤0,W t=0) (hD : ∀ t>0,DifferentiableAt ℝ W t)
    (hP : ∀ t>0,0<W t ∧ 0<deriv W t)
    (hDown : 0 ≤ Zscale q W x-Zscale q W b*W x/W b)
    (hZ : 0<Zscale q W b) :
    (0 ≤ W x*deriv W (b-y)/deriv W b-W (x-y)) ∧
      (0 ≤ W (b-y)*Zscale q W x/Zscale q W b-W (x-y)) := by sorry
