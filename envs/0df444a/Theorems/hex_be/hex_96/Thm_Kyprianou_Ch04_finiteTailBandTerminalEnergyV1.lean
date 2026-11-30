-- Prove2me | Theorems.hex_be.hex_96.Thm_Kyprianou_Ch04_finiteTailBandTerminalEnergyV1
-- name    : Kyprianou.Ch04.finiteTailBandTerminalEnergyV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:52:49.277066+00:00
-- url     : https://prove2.me/theorems/be96f2ac-b047-5b83-a29a-865c974a79a7
-- title:
--   finiteTailBandTerminalEnergyV1
-- statement:
--   The terminal rectangular energy is bounded by time times the small-jump quadratic tail.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.finiteTailBandTerminalEnergyV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (hν : IsLevyMeasure ν) (N : PoissonRandomMeasure.{0,0,0} P ν)
    (a b : ℝ) (ha : 0 < a) (hb : b < 1) (t T : NNReal) (ht : t ≤ T) :
    let B : Set ℝ := {x | a < |x| ∧ |x| ≤ b}
    let D := fun w => (∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ B, z.2 ∂(N.N w)) -
      (t:ℝ)*∫ x in B, x ∂ν
    (∫⁻ w, (‖D w‖₊ : ENNReal)^2 ∂P) ≤
      ENNReal.ofReal ((T:ℝ)*(∫⁻ z in {z : ℝ | |z| ≤ b}, ENNReal.ofReal (z^2) ∂ν).toReal) := by
  sorry
