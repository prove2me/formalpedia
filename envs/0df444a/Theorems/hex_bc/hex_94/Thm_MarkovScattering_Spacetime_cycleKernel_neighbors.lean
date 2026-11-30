-- Prove2me | Theorems.hex_bc.hex_94.Thm_MarkovScattering_Spacetime_cycleKernel_neighbors
-- name    : MarkovScattering.Spacetime.cycleKernel_neighbors
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:25:38.996271+00:00
-- url     : https://prove2.me/theorems/bc94c956-a245-5a92-867f-61ae89cce81d
-- title:
--   Transition probabilities at the two cycle neighbors
-- statement:
--   For n ≥ 3 the normalized forward and backward probabilities at every vertex are exp(η)/E(η) and exp(−η)/E(η), respectively.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L112-L116

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

theorem MarkovScattering.Spacetime.cycleKernel_neighbors :
  ∀ (n : ℕ),
    LE.le.{0} 3 n →
      ∀ (η : ℝ) (x : ZMod n),
        Eq.{1} (MarkovScattering.Spacetime.cycleKernel n η x (HAdd.hAdd.{0, 0, 0} x 1))
            (HDiv.hDiv.{0, 0, 0} (Real.exp η) (MarkovScattering.Spacetime.cycleEnergy η)) ∧
          Eq.{1} (MarkovScattering.Spacetime.cycleKernel n η x (HSub.hSub.{0, 0, 0} x 1))
            (HDiv.hDiv.{0, 0, 0} (Real.exp (Neg.neg.{0} η)) (MarkovScattering.Spacetime.cycleEnergy η)) := by sorry
