-- Prove2me | Theorems.hex_70.hex_61.Thm_LoeffenRenaud2010_Bridges_actual_finite_activity_origin_coefficient
-- name    : LoeffenRenaud2010.Bridges.actual_finite_activity_origin_coefficient
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:26:21.39234+00:00
-- url     : https://prove2.me/theorems/70617541-a678-51f2-a58d-d3a4263cf5d7
-- title:
--   The liquidation threshold makes the finite-activity zero-barrier coefficient nonnegative
-- statement:
--   At zero the renewal series gives reciprocal drift, and the threshold makes its signed numerator nonnegative.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_finite_activity_origin_coefficient {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (q S K : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (hσ : X.σ=0)
    (hfin : X.ν (Iio (0 : ℝ)) < ⊤)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν))
    (hth : K*(∫ y in Iio (0 : ℝ), -y ∂X.ν)+S*q ≤ X.drift) :
    0 ≤ LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K 0 := by
  sorry
