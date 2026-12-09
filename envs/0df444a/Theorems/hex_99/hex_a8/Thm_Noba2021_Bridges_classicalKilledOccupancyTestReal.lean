-- Prove2me | Theorems.hex_99.hex_a8.Thm_Noba2021_Bridges_classicalKilledOccupancyTestReal
-- name    : Noba2021.Bridges.classicalKilledOccupancyTestReal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:13:38.222722+00:00
-- url     : https://prove2.me/theorems/99a8aa6a-26aa-5304-b91c-c49ec136de3c
-- title:
--   Bounded nonnegative continuation integrates against the real killed scale density
-- statement:
--   Pass the exact killed occupation formula through real integrals; positive discount bounds the entire time integral.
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
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.classicalKilledOccupancyTestReal {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Measurable (fun p : ℝ≥0×Ω => X p.1 p.2))
    (a q : ℝ) (W : ℝ → ℝ) (hW : Continuous W) (x : ℝ)
    (U : Measure ℝ) (hU : IsIntervalKilledResolvent P X q a U)
    (hK : U=(volume.restrict (Icc 0 a)).withDensity
      (fun y => ENNReal.ofReal (killedIntervalDensity W a x y)))
    (hK₀ : ∀ y∈Ioo 0 a, 0 ≤ killedIntervalDensity W a x y)
    (hT : Measurable (fun ω => (min (tauMinus X 0 ω) (tauPlus X a ω):ℝ≥0∞)))
    (H : ℝ → ℝ) (hH : Measurable H) (hH₀ : ∀ y, 0 ≤ H y)
    (hH₁ : ∀ y,H y ≤ 1) (hq : 0<q) :
    (∫ ω, ∫ t in Ici (0:ℝ),
      if (Real.toNNReal t:WithTop ℝ≥0) < min (tauMinus X 0 ω) (tauPlus X a ω)
      then Real.exp (-q*t)*H (X (Real.toNNReal t) ω) else 0
      ∂(volume : Measure ℝ) ∂P) =
    ∫ y in Ioo (0:ℝ) a, killedIntervalDensity W a x y*H y ∂volume := by sorry
