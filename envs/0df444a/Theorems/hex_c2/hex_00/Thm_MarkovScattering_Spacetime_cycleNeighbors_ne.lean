-- Prove2me | Theorems.hex_c2.hex_00.Thm_MarkovScattering_Spacetime_cycleNeighbors_ne
-- name    : MarkovScattering.Spacetime.cycleNeighbors_ne
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:25:26.858961+00:00
-- url     : https://prove2.me/theorems/c2006a01-78d3-56d5-b1b6-c008e3ae3f64
-- title:
--   Distinct forward and backward neighbors
-- statement:
--   If n ≥ 3, then x + 1 and x − 1 are distinct for every x in ℤ/nℤ.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L99-L110

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

theorem MarkovScattering.Spacetime.cycleNeighbors_ne :
  ∀ (n : ℕ), LE.le.{0} 3 n → ∀ (x : ZMod n), Ne.{1} (HAdd.hAdd.{0, 0, 0} x 1) (HSub.hSub.{0, 0, 0} x 1) := by sorry
