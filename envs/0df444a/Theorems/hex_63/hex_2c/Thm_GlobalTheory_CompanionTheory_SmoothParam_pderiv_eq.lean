-- Prove2me | Theorems.hex_63.hex_2c.Thm_GlobalTheory_CompanionTheory_SmoothParam_pderiv_eq
-- name    : GlobalTheory.CompanionTheory.SmoothParam.pderiv_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T12:14:27.645009+00:00
-- url     : https://prove2.me/theorems/632ce3e2-09de-484e-9cb4-36ac2387e9eb
-- title:
--   Smooth Param: pderiv eq
-- statement:
--   The Smooth Param construction uses the pderiv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffIntegralDensity.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffIntegralDensity.lean#L22-L25

import Mathlib
import Definitions.hex_f6.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffIntegralDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothParam
variable {Ω P Y F : Type} [MeasurableSpace Ω] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Y]

theorem GlobalTheory.CompanionTheory.SmoothParam.pderiv_eq {H : P × Y → F} (hH : Differentiable ℝ H) :
    pderiv H = fun z => (fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ P Y) := by sorry
