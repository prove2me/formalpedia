-- Prove2me | Theorems.hex_75.hex_ad.Thm_MarkovScattering_Spacetime_cycleWeight_add_tilt
-- name    : MarkovScattering.Spacetime.cycleWeight_add_tilt
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:41:06.171323+00:00
-- url     : https://prove2.me/theorems/75ad383b-90bb-5ea4-8563-0690ff69e141
-- title:
--   Exponential tilting of cycle weights
-- statement:
--   For n ≥ 3, the weight at real tilt η+s equals the weight at η times exp(sδ(x,y)), where δ is +1 for y = x+1 and −1 otherwise.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L124-L132

import Definitions.hex_ab.hex_3a.Def_MarkovScattering_ArchiveInterface_SpacetimeCycle_d6bf1f589b7e
import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

theorem MarkovScattering.Spacetime.cycleWeight_add_tilt :
  ∀ (n : ℕ),
    LE.le.{0} 3 n →
      ∀ (η s : ℝ) (x y : ZMod n),
        Eq.{1} (MarkovScattering.Spacetime.cycleWeight n (HAdd.hAdd.{0, 0, 0} η s) x y)
          (HMul.hMul.{0, 0, 0} (Real.exp (HMul.hMul.{0, 0, 0} s (MarkovScattering.Spacetime.cycleDisplacement n x y)))
            (MarkovScattering.Spacetime.cycleWeight n η x y)) := by sorry
