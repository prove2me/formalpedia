-- Prove2me | Theorems.hex_51.hex_4a.Thm_MarkovScattering_BeamNormalAsymmetry_aa_pos
-- name    : MarkovScattering.BeamNormalAsymmetry.aa_pos
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:27:02.77954+00:00
-- url     : https://prove2.me/theorems/514abb88-96ce-59c3-b06f-f0f0fb68ba03
-- title:
--   Positive forward half-angle factor
-- statement:
--   For 0 < θ < π, the factor a(θ) = (1−cos(θ))/2 is positive.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/BeamNormalAsymmetry.lean#L66-L70

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

theorem MarkovScattering.BeamNormalAsymmetry.aa_pos :
  ∀ {θ : ℝ}, LT.lt.{0} 0 θ → LT.lt.{0} θ Real.pi → LT.lt.{0} 0 (MarkovScattering.BeamNormalAsymmetry.aa θ) := by sorry
