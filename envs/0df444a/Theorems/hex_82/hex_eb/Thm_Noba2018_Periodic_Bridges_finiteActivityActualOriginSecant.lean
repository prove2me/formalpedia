-- Prove2me | Theorems.hex_82.hex_eb.Thm_Noba2018_Periodic_Bridges_finiteActivityActualOriginSecant
-- name    : Noba2018.Periodic.Bridges.finiteActivityActualOriginSecant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:38:21.163951+00:00
-- url     : https://prove2.me/theorems/82eb879f-62c0-5c74-a9fd-96d1b022bddb
-- title:
--   Actual finite-activity scale secant at zero
-- statement:
--   Evaluate the linear part of the renewal equation and show the jump-convolution remainder is negligible after division by reserve.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_48.hex_bf.Thm_Noba2018_Periodic_Bridges_finiteActivityVolterraNoStanding
import Theorems.hex_ee.hex_74.Thm_Noba2018_Periodic_Bridges_rightPrimitiveAverageLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Interval Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.finiteActivityActualOriginSecant {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hBV : L.BoundedVariation) (hFinite : L.ν (Iio (0 : ℝ)) < ⊤) :
    rightSlopeZero W = (((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2 : ℝ) : EReal) := by sorry
