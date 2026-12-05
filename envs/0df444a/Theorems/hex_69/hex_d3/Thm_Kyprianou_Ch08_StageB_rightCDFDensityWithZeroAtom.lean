-- Prove2me | Theorems.hex_69.hex_d3.Thm_Kyprianou_Ch08_StageB_rightCDFDensityWithZeroAtom
-- name    : Kyprianou.Ch08.StageB.rightCDFDensityWithZeroAtom
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:52:20.037451+00:00
-- url     : https://prove2.me/theorems/69d3b995-8e9c-53a4-9f54-9a1941d8f6c3
-- title:
--   Occupied CDF reconstruction including the origin atom
-- statement:
--   A measure supported on [0,a] with a continuous nonnegative real CDF there has its CDF value at zero as an atom and the right derivative as density on (0,a).
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- A supported occupation measure is determined by its continuous one-sided
CDF, with the CDF value at zero retained as an atom. -/

theorem Kyprianou.Ch08.StageB.rightCDFDensityWithZeroAtom (U : Measure ℝ) (a : ℝ) (ha : 0 ≤ a) (F D : ℝ → ℝ)
    (hS : U (Icc (0 : ℝ) a)ᶜ = 0)
    (hF : ContinuousOn F (Icc (0 : ℝ) a))
    (hN : ∀ y ∈ Icc (0 : ℝ) a, 0 ≤ F y)
    (hC : ∀ y ∈ Icc (0 : ℝ) a, U (Iic y) = ENNReal.ofReal (F y))
    (hD : ∀ y ∈ Ioo (0 : ℝ) a, HasDerivWithinAt F (D y) (Ioi y) y) :
    U = ENNReal.ofReal (F 0) • Measure.dirac (0 : ℝ) +
      (volume.restrict (Ioo 0 a)).withDensity (fun y => ENNReal.ofReal (D y)) := by sorry
