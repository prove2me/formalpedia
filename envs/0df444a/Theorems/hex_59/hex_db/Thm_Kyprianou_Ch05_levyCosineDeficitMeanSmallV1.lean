-- Prove2me | Theorems.hex_59.hex_db.Thm_Kyprianou_Ch05_levyCosineDeficitMeanSmallV1
-- name    : Kyprianou.Ch05.levyCosineDeficitMeanSmallV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:16.646398+00:00
-- url     : https://prove2.me/theorems/59db25f4-1288-5d19-b9b6-b0d24d07e5a1
-- title:
--   Vanishing Cesaro exponential cosine-deficit mean under an infinite measure
-- statement:
--   Choose a large finite measure restriction using sigma-finiteness and infinite total mass, normalise it to a probability measure with no mass at zero, apply the Jensen restriction bound pointwise, then integrate the uniform mixed cosine-exponential mean bound.
-- source:
--   Kyprianou (2006), Exercise 5.9; Jensen-Wiener argument

import Mathlib
open MeasureTheory Filter Set Function
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyCosineDeficitMeanSmallV1
    (ν : Measure ℝ) [SigmaFinite ν] (hinf : ν univ = ⊤) (hzero : ν {0} = 0)
    (hi : ∀ u : ℝ, Integrable (fun z => 1 - Real.cos (u * z)) ν)
    (t : ℝ) (ht : 0 < t) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ U : ℝ, R ≤ U →
      (∫⁻ u in Icc (0 : ℝ) U,
        ENNReal.ofReal (Real.exp (-2 * t * (∫ z, 1 - Real.cos (u * z) ∂ν))) ∂volume) *
          (ENNReal.ofReal U)⁻¹ ≤ ε := by sorry
