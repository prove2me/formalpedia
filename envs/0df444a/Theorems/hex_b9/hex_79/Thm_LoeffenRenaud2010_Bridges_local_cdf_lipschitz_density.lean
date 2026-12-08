-- Prove2me | Theorems.hex_b9.hex_79.Thm_LoeffenRenaud2010_Bridges_local_cdf_lipschitz_density
-- name    : LoeffenRenaud2010.Bridges.local_cdf_lipschitz_density
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:25:19.583993+00:00
-- url     : https://prove2.me/theorems/b9794c3e-a246-575a-a6e2-ca67f3276278
-- title:
--   An absolutely continuous distribution function gives a local density
-- statement:
--   The derivative of the absolutely continuous distribution function reconstructs the measure on each interval, hence on Borel sets.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.local_cdf_lipschitz_density (ν : Measure ℝ) (G : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hfin : ν (Ico a b) < ⊤)
    (hM : MonotoneOn G (Icc a b))
    (hAC : AbsolutelyContinuousOnInterval G a b)
    (hMass : ∀ u v, a ≤ u → v ≤ b → u < v →
      ν (Ico u v)=ENNReal.ofReal (G v-G u)) :
    ν.restrict (Ico a b) ≪ (volume : Measure ℝ) := by
  sorry
