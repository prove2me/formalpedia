-- Prove2me | Theorems.hex_7f.hex_14.Thm_MarkovScattering_Spacetime_cycleWeight_row_sum
-- name    : MarkovScattering.Spacetime.cycleWeight_row_sum
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:24:48.608924+00:00
-- url     : https://prove2.me/theorems/7f140ef9-07ab-5d56-b57c-46984dd33e3c
-- title:
--   Row sum of the biased cycle
-- statement:
--   For every positive n, real tilt η and vertex x, the sum of the unnormalized weights from x to all vertices is E(η).
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L33-L36

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

theorem MarkovScattering.Spacetime.cycleWeight_row_sum :
  ∀ (n : ℕ) [inst : NeZero.{0} n] (η : ℝ) (x : ZMod n),
    Eq.{1} (∑ y, MarkovScattering.Spacetime.cycleWeight n η x y) (MarkovScattering.Spacetime.cycleEnergy η) := by sorry
