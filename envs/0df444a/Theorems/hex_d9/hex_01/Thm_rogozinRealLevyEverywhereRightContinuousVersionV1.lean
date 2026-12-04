-- Prove2me | Theorems.hex_d9.hex_01.Thm_rogozinRealLevyEverywhereRightContinuousVersionV1
-- name    : rogozinRealLevyEverywhereRightContinuousVersionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:13:36.188622+00:00
-- url     : https://prove2.me/theorems/d901aa76-bb1f-53c5-8b1e-f14c04d332b9
-- title:
--   Right-continuous zero-start version of a real Lévy process
-- statement:
--   Modify on a measurable null set by the zero path. The modified process satisfies the same real Lévy conditions, every path is right continuous and starts at zero, and the versions coincide simultaneously in time almost surely.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.7

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem rogozinRealLevyEverywhereRightContinuousVersionV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) :
    ∃ Y : NNReal → Ω → ℝ, IsRealLevyProcess P Y ∧ (∀ w, Y 0 w = 0) ∧
      (∀ w t, ContinuousWithinAt (fun r => Y r w) (Ici t) t) ∧
      (∀ᵐ w ∂P, ∀ t, Y t w = X t w) := by sorry
