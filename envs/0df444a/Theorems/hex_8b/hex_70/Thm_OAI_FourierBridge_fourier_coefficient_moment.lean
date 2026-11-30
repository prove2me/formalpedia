-- Prove2me | Theorems.hex_8b.hex_70.Thm_OAI_FourierBridge_fourier_coefficient_moment
-- name    : OAI.FourierBridge.fourier_coefficient_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:14:07.041782+00:00
-- url     : https://prove2.me/theorems/8b708389-77f1-43c7-9738-ed26975653e9
-- title:
--   Fourier Bridge: fourier coefficient moment
-- statement:
--   The Fourier Bridge construction uses the fourier coefficient moment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Mellin/LogProfiles.lean#L454-L460
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Mellin/LogProfiles.lean#L454-L460

import Definitions.hex_a7.hex_a6.Def_OAI_NumberTheory_DirichletL_Mellin_ExponentialSmoothing
import Definitions.hex_8f.hex_15.Def_OAI_NumberTheory_DirichletL_Mellin_LogProfiles
set_option autoImplicit false
open OAI
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open scoped ContDiff Manifold
open OAI.FourierBridge

theorem OAI.FourierBridge.fourier_coefficient_moment (g : 𝓢(ℝ, ℂ)) (J : ℕ) :
    ∫ t : ℝ, ‖t‖ ^ J * ‖(𝓕 g) t‖ ≤
      (2 ^ (volume : Measure ℝ).integrablePower *
        ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) *
      ((SchwartzMap.seminorm ℝ 0 0) (𝓕 g) +
        (SchwartzMap.seminorm ℝ (J + (volume : Measure ℝ).integrablePower) 0) (𝓕 g)) := by sorry
