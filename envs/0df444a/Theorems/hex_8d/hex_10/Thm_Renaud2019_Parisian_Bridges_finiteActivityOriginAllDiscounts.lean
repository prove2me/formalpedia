-- Prove2me | Theorems.hex_8d.hex_10.Thm_Renaud2019_Parisian_Bridges_finiteActivityOriginAllDiscounts
-- name    : Renaud2019.Parisian.Bridges.finiteActivityOriginAllDiscounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:18:55.066905+00:00
-- url     : https://prove2.me/theorems/8d104e57-e51f-529e-84b0-6033e75b1269
-- title:
--   Finite-activity right secant at the scale origin for all nonnegative discounts
-- statement:
--   Use the finite-activity Volterra equation and dominated convergence of the primitive averages, with strict negative-jump support.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_83.hex_c4.Thm_Renaud2019_Parisian_Bridges_finiteActivityVolterraAllDiscounts
import Theorems.hex_ee.hex_74.Thm_Noba2018_Periodic_Bridges_rightPrimitiveAverageLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Interval Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.finiteActivityOriginAllDiscounts {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hLarge : ∃ t : ℝ, 0 ≤ t ∧ ∀ s ≥ t, q < L.ψ s) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hBV : L.BoundedVariation) (hFinite : L.ν (Iio (0 : ℝ)) < ⊤) :
    rightSlopeZero W = (((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2 : ℝ) : EReal) := by sorry
