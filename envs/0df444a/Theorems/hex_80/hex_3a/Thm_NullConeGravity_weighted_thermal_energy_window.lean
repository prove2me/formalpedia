-- Prove2me | Theorems.hex_80.hex_3a.Thm_NullConeGravity_weighted_thermal_energy_window
-- name    : NullConeGravity.weighted_thermal_energy_window
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:58:01.594581+00:00
-- url     : https://prove2.me/theorems/803ac4e1-b5e7-4c42-b255-dc3414f88047
-- title:
--   Weighted thermal energy-window bound in Appendix E.2
-- statement:
--   For real energies with positive integer trace multiplicities, a uniform bound Z on the finite partial thermal traces gives a finite set of all energies at most R. The total multiplicity in this window is at most exp(βR) Z for positive β.
-- source:
--   https://arxiv.org/html/2611.34924v1#A5.E12

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

theorem NullConeGravity.weighted_thermal_energy_window {ι : Type*} (energy : ι → ℝ) (multiplicity : ι → ℕ)
    (positiveMultiplicity : ∀ i, 1 ≤ multiplicity i)
    (β R Z : ℝ) (positiveTemperature : 0 < β)
    (traceBound : ∀ S : Finset ι,
      (∑ i ∈ S, (multiplicity i : ℝ) * Real.exp (-(β * energy i))) ≤ Z) :
    ∃ S : Finset ι,
      (∀ i, i ∈ S ↔ energy i ≤ R) ∧
      (∑ i ∈ S, (multiplicity i : ℝ)) ≤ Real.exp (β * R) * Z := by
  sorry
