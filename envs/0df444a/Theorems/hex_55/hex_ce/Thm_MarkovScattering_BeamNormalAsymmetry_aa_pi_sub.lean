-- Prove2me | Theorems.hex_55.hex_ce.Thm_MarkovScattering_BeamNormalAsymmetry_aa_pi_sub
-- name    : MarkovScattering.BeamNormalAsymmetry.aa_pi_sub
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:27:16.100648+00:00
-- url     : https://prove2.me/theorems/55ce243b-443a-5dc5-9c20-72956cd4865d
-- title:
--   Angle reflection exchanges the forward half-angle factor
-- statement:
--   For every real θ, a(π−θ) = d(θ), where a(θ) = (1−cos(θ))/2 and d(θ) = (1+cos(θ))/2.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/BeamNormalAsymmetry.lean#L93-L94

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

theorem MarkovScattering.BeamNormalAsymmetry.aa_pi_sub :
  ∀ (θ : ℝ),
    Eq.{1} (MarkovScattering.BeamNormalAsymmetry.aa (HSub.hSub.{0, 0, 0} Real.pi θ))
      (MarkovScattering.BeamNormalAsymmetry.dd θ) := by sorry
