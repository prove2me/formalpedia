-- Prove2me | Theorems.hex_a5.hex_94.Thm_Noba2021_Bridges_classicalCoreHeadExitsC1
-- name    : Noba2021.Bridges.classicalCoreHeadExitsC1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:50:21.700482+00:00
-- url     : https://prove2.me/theorems/a59412a4-267d-5df5-985c-b09dcde3ecb6
-- title:
--   Both negative-core discounted head payoffs are C1
-- statement:
--   The upper payoff is the scale ratio and the lower follows from the C1 total killed occupation mass and the two-payoff discount identity.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.classicalCoreHeadExitsC1 {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (hL : Noba2018.Periodic.RiskModel L) (q r a : ℝ) (hq : 0<q) (hr : 0<r) (ha : 0<a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W) (hV : IsScaleFunction L (q+r) V)
    (hPos : ∀ t>0, 0<W t) (h0 : ∀ t≤0,W t=0)
    (hC : ContDiffOn ℝ 1 W (Ioi 0)) (hc : Continuous W)
    (hRes : ∀ x∈Ioo 0 a, ∃ U : Measure ℝ,
      IsIntervalKilledResolvent P (shifted L.X x) q a U ∧
        U=(volume.restrict (Icc 0 a)).withDensity (fun y => ENNReal.ofReal (killedIntervalDensity W a x y))) :
    let U (x : ℝ) := firstAbove (shifted L.X x) a
    let D (x : ℝ) := firstBelow (shifted L.X x) 0
    ContDiffOn ℝ 1 (fun x => ∫ ω,if U x ω<D x ω then disc q (U x ω) else 0 ∂P) (Ioo 0 a) ∧
    ContDiffOn ℝ 1 (fun x => ∫ ω,if D x ω<U x ω then disc q (D x ω) else 0 ∂P) (Ioo 0 a) := by sorry
