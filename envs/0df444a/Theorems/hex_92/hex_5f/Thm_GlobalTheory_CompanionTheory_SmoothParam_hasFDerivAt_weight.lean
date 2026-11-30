-- Prove2me | Theorems.hex_92.hex_5f.Thm_GlobalTheory_CompanionTheory_SmoothParam_hasFDerivAt_weight
-- name    : GlobalTheory.CompanionTheory.SmoothParam.hasFDerivAt_weight
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:07:10.431441+00:00
-- url     : https://prove2.me/theorems/925fc247-aeb7-4f43-8d2b-1980a42cf179
-- title:
--   Smooth Param: has FDeriv At weight
-- statement:
--   The Smooth Param construction uses the has FDeriv At weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffIntegralDensity.lean#L48-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffIntegralDensity.lean#L48-L72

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

theorem GlobalTheory.CompanionTheory.SmoothParam.hasFDerivAt_weight {ν : Measure Ω} {u : Ω → ℝ} {ψ : Ω → Y} {K : Set Y}
    (hu : Integrable u ν) (hψ : AEStronglyMeasurable ψ ν) (hK : IsCompact K)
    (hψK : ∀ᵐ x ∂ν, ψ x ∈ K) [CompleteSpace F] {H : P × Y → F} (hH : ContDiff ℝ ∞ H) (p₀ : P) :
    HasFDerivAt (fun p => ∫ x, u x • H (p, ψ x) ∂ν)
      (∫ x, u x • pderiv H (p₀, ψ x) ∂ν) p₀ := by sorry
