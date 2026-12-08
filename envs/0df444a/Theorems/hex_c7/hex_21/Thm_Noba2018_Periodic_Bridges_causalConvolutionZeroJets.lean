-- Prove2me | Theorems.hex_c7.hex_21.Thm_Noba2018_Periodic_Bridges_causalConvolutionZeroJets
-- name    : Noba2018.Periodic.Bridges.causalConvolutionZeroJets
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:16:01.182176+00:00
-- url     : https://prove2.me/theorems/c721a84c-bddc-5b1d-8afb-ff3d48343be4
-- title:
--   Zero first and Gaussian second jet of a causal convolution at the join
-- statement:
--   Use the estimate by the first primitive to kill the first jet and the Gaussian origin limit to kill the second.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_2e.hex_e2.Thm_Noba2018_Periodic_Bridges_zeroLeftDerivOfVanishingSlopeBound
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.NormNum
open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.causalConvolutionZeroJets (C U A : ℝ → ℝ) (M : ℝ)
    (hC : ∀ t ≤ 0, C t = 0)
    (hU : Tendsto U (𝓝[>] (0:ℝ)) (𝓝 0))
    (hV : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |C t| ≤ t*(M*U t))
    (hD : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |deriv C t| ≤ t*(M*A t)) :
    HasDerivAt C 0 0 ∧
    (Tendsto A (𝓝[>] (0:ℝ)) (𝓝 0) → HasDerivAt (deriv C) 0 0) := by sorry
