-- Prove2me | Theorems.hex_cc.hex_26.Thm_MarkovScattering_Spacetime_cycleKernel_retilt
-- name    : MarkovScattering.Spacetime.cycleKernel_retilt
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:41:44.334269+00:00
-- url     : https://prove2.me/theorems/cc26f6b1-2c58-51bc-8df5-b90b9807e0c4
-- title:
--   Exponential retilting of the normalized cycle kernel
-- statement:
--   For n ≥ 3, multiply each entry of the kernel at tilt η by exp(sδ(x,y)) and normalize to unit row sum. The result is the kernel at tilt η+s, where δ is +1 for y = x+1 and −1 otherwise.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L136-L147

import Definitions.hex_ab.hex_3a.Def_MarkovScattering_ArchiveInterface_SpacetimeCycle_d6bf1f589b7e
import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

theorem MarkovScattering.Spacetime.cycleKernel_retilt :
  ∀ (n : ℕ) [inst : NeZero.{0} n],
    LE.le.{0} 3 n →
      ∀ (η s : ℝ) (x y : ZMod n),
        Eq.{1} (MarkovScattering.Spacetime.cycleKernel n (HAdd.hAdd.{0, 0, 0} η s) x y)
          (HDiv.hDiv.{0, 0, 0}
            (HMul.hMul.{0, 0, 0} (Real.exp (HMul.hMul.{0, 0, 0} s (MarkovScattering.Spacetime.cycleDisplacement n x y)))
              (MarkovScattering.Spacetime.cycleKernel n η x y))
            (∑ z,
              HMul.hMul.{0, 0, 0} (Real.exp (HMul.hMul.{0, 0, 0} s (MarkovScattering.Spacetime.cycleDisplacement n x z)))
                (MarkovScattering.Spacetime.cycleKernel n η x z))) := by sorry
