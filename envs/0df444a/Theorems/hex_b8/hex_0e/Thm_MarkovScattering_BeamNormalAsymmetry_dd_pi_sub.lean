-- Prove2me | Theorems.hex_b8.hex_0e.Thm_MarkovScattering_BeamNormalAsymmetry_dd_pi_sub
-- name    : MarkovScattering.BeamNormalAsymmetry.dd_pi_sub
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:27:32.388713+00:00
-- url     : https://prove2.me/theorems/b80eeca2-b0d0-5c8d-90c4-dbd95303003c
-- title:
--   Angle reflection exchanges the backward half-angle factor
-- statement:
--   For every real θ, d(π−θ) = a(θ), where a(θ) = (1−cos(θ))/2 and d(θ) = (1+cos(θ))/2.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/BeamNormalAsymmetry.lean#L96-L97

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

theorem MarkovScattering.BeamNormalAsymmetry.dd_pi_sub :
  ∀ (θ : ℝ),
    Eq.{1} (MarkovScattering.BeamNormalAsymmetry.dd (HSub.hSub.{0, 0, 0} Real.pi θ))
      (MarkovScattering.BeamNormalAsymmetry.aa θ) := by sorry
