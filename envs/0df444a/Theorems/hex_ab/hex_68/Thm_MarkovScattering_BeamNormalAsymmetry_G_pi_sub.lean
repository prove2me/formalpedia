-- Prove2me | Theorems.hex_ab.hex_68.Thm_MarkovScattering_BeamNormalAsymmetry_G_pi_sub
-- name    : MarkovScattering.BeamNormalAsymmetry.G_pi_sub
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:28:14.791655+00:00
-- url     : https://prove2.me/theorems/ab68b574-3d70-5984-9795-eb66caf3f25d
-- title:
--   Odd reflection of the prefactor-free Møller asymmetry
-- statement:
--   For real κ and θ, the prefactor-free expression satisfies G(κ, π−θ) = −G(κ, θ).
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/BeamNormalAsymmetry.lean#L108-L110

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

theorem MarkovScattering.BeamNormalAsymmetry.G_pi_sub :
  ∀ (κ θ : ℝ),
    Eq.{1} (MarkovScattering.BeamNormalAsymmetry.G κ (HSub.hSub.{0, 0, 0} Real.pi θ))
      (Neg.neg.{0} (MarkovScattering.BeamNormalAsymmetry.G κ θ)) := by sorry
