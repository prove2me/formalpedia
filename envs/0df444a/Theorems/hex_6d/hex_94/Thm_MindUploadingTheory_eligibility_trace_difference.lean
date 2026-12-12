-- Prove2me | Theorems.hex_6d.hex_94.Thm_MindUploadingTheory_eligibility_trace_difference
-- name    : MindUploadingTheory.eligibility_trace_difference
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:53:26.444813+00:00
-- url     : https://prove2.me/theorems/6d94c076-e754-56e8-acc3-5c1b98ba1d95
-- title:
--   An initial eligibility-trace discrepancy decays exponentially
-- statement:
--   For two classical solutions of e'=−e/τ+ψ with the same forcing on [0,T], where τ>0 and T≥0, their difference at every time is their initial difference multiplied by exp(−t/τ).
-- source:
--   https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/blob/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book/chapters/03-physics-biology-neuroscience.md, §B15, displayed three-factor learning equations and B15-L1/B15-L2. Classical differentiability on the finite interval and continuity of the modulation input are made explicit so the ordinary-ODE and integral formulas are well-defined. https://pmc.ncbi.nlm.nih.gov/articles/PMC4225776/ is biological motivation only, not the source of this mathematical theorem.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory

namespace MindUploadingTheory
theorem eligibility_trace_difference
    (τ T : ℝ) (hτ : 0 < τ) (hT : 0 ≤ T)
    (e₁ e₂ ψ : ℝ → ℝ)
    (he₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt e₁ (-e₁ t / τ + ψ t) t)
    (he₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt e₂ (-e₂ t / τ + ψ t) t) :
    ∀ t ∈ Set.Icc 0 T,
      e₁ t - e₂ t = (e₁ 0 - e₂ 0) * Real.exp (-t / τ) := by sorry
end MindUploadingTheory
