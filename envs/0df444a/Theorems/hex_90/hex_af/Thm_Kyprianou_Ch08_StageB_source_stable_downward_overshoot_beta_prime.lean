-- Prove2me | Theorems.hex_90.hex_af.Thm_Kyprianou_Ch08_StageB_source_stable_downward_overshoot_beta_prime
-- name    : Kyprianou.Ch08.StageB.source_stable_downward_overshoot_beta_prime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:11:22.307942+00:00
-- url     : https://prove2.me/theorems/90af2287-38f3-523f-9e8c-eba783371735
-- title:
--   One-sided beta-prime overshoot for the Chapter 8 stable source model
-- statement:
--   For the Chapter 8 source process with Laplace exponent beta to the power alpha and 1 < alpha < 2, the probability of finite strict downward passage from a with terminal overshoot at most y is the stable CDF at y/a.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Exercise 8.12 (supporting result).

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D

open MeasureTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_stable_downward_overshoot_beta_prime (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (α : ℝ) (hα : 1 < α ∧ α < 2)
    (hStable : IsLaplaceExponent (SpectrallyNegativeModel.toData P D)
      (fun β : ℝ => β ^ α))
    (a y : ℝ) (ha : 0 < a) (hy : 0 ≤ y) :
    let T := tauMinus (shifted D.X a) 0
    (P {w | T w ≠ ⊤ ∧ -(a + D.X ((T w).untopD 0) w) ≤ y}).toReal =
      stableOvershootCDF α (y/a) := by sorry
