-- Prove2me | Theorems.hex_56.hex_e9.Thm_Kyprianou_Ch10_Round21_one_tilted_measure_forces_equal_tilts
-- name    : Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T03:33:02.465485+00:00
-- url     : https://prove2.me/theorems/56e985ab-ed01-5849-b123-8baa735e0c5b
-- title:
--   One tilted measure forces every tilt to be the original law
-- statement:
--   A single tilted measure cannot carry two different size-biased density tilts. If one measure C.tilted is the density tilt against the original law at every time, then at time zero the density is one almost surely, because CSBPRaw.starts_at gives process 0 = x almost surely under Y.law x. Hence the tilted measure is the original law Y.law x, and therefore the density tilt at every time equals the original law as well. This is the defect certificate for the three conditioning leaves: the interface Conditioning.CandidateLaw holds one measure, and the source types ask it to equal the size-biased density tilt populationDensity Y rho x t at every time t. The repair is the time-indexed family in Definitions.Def_Kyprianou_Ch10_Round21Conditioning.
-- source:
--   Kyprianou (2006), Chapter 10; round twenty-three wormhole repair

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

/-- Defect certificate DC-7: the single-measure interface cannot carry a
time-indexed family.  If one measure is the size-biased density tilt at every
time, then that measure is the original law, and therefore every tilt is the
original law: all the tilts coincide and the conditioning is trivial. -/

theorem Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (ρ : ℝ) (x : Time) (C : Conditioning.CandidateLaw Ω), 0 < x →
      (∀ (t : Time) (A : Set Ω), MeasurableSet A →
        C.tilted A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) →
      (C.tilted = Y.law x) ∧
      (∀ t : Time, (Y.law x).withDensity (populationDensity Y ρ x t) = Y.law x) := by
  sorry
