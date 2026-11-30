-- Prove2me | Theorems.hex_71.hex_6f.Thm_MarkovScattering_BeamNormalAsymmetry_W_pi_sub
-- name    : MarkovScattering.BeamNormalAsymmetry.W_pi_sub
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:27:52.659055+00:00
-- url     : https://prove2.me/theorems/716fe47e-a00a-502b-96e1-334d15bf8503
-- title:
--   Even reflection of the Møller angular denominator
-- statement:
--   For real κ and θ, the angular denominator satisfies W(κ, π−θ) = W(κ, θ).
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/BeamNormalAsymmetry.lean#L104-L105

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

theorem MarkovScattering.BeamNormalAsymmetry.W_pi_sub :
  ∀ (κ θ : ℝ),
    Eq.{1} (MarkovScattering.BeamNormalAsymmetry.W κ (HSub.hSub.{0, 0, 0} Real.pi θ))
      (MarkovScattering.BeamNormalAsymmetry.W κ θ) := by sorry
