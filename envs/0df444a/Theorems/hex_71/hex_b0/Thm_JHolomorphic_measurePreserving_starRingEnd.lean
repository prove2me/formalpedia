-- Prove2me | Theorems.hex_71.hex_b0.Thm_JHolomorphic_measurePreserving_starRingEnd
-- name    : JHolomorphic.measurePreserving_starRingEnd
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T16:04:17.508158+00:00
-- url     : https://prove2.me/theorems/71b09f09-4a79-512a-a043-4c132cd2736a
-- title:
--   Complex conjugation preserves Lebesgue measure on the plane
-- statement:
--   Complex conjugation $z\mapsto\bar z$ is a measure-preserving map of $\mathbb C$ with Lebesgue measure to itself.
--
--   Role: a basic change-of-variables fact for reflections across the real axis, used to compare integrals over the upper and lower half-planes.
--
--   **Formalization Note** Stated as `MeasurePreserving (starRingEnd ℂ) volume volume` for the Lebesgue measure `volume` on `ℂ`.
-- source:
--   Standard measure theory

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving

namespace JHolomorphic

open MeasureTheory

/-- Complex conjugation `z ↦ z̄` preserves Lebesgue measure on `ℂ`. -/
theorem measurePreserving_starRingEnd :
    MeasurePreserving (starRingEnd ℂ) (volume : Measure ℂ) volume := by
  sorry

end JHolomorphic
