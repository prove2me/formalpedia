-- Prove2me | Theorems.hex_c1.hex_e2.Thm_MarkovScattering_BeamNormalAsymmetry_numer_pi_sub
-- name    : MarkovScattering.BeamNormalAsymmetry.numer_pi_sub
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:27:39.327769+00:00
-- url     : https://prove2.me/theorems/c1e2b38d-37c0-5844-bf03-a508043199bf
-- title:
--   Odd reflection of the Møller asymmetry numerator
-- statement:
--   For real κ and θ, the numerator of the closed form at π−θ is the negative of its value at θ.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/BeamNormalAsymmetry.lean#L100-L102

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

theorem MarkovScattering.BeamNormalAsymmetry.numer_pi_sub :
  ∀ (κ θ : ℝ),
    Eq.{1} (MarkovScattering.BeamNormalAsymmetry.numer κ (HSub.hSub.{0, 0, 0} Real.pi θ))
      (Neg.neg.{0} (MarkovScattering.BeamNormalAsymmetry.numer κ θ)) := by sorry
