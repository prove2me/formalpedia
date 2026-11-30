-- Prove2me | Theorems.hex_a1.hex_b1.Thm_DifferentiableLines_differentiableAt_of_lines
-- name    : DifferentiableLines.differentiableAt_of_lines
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:43:29.508096+00:00
-- url     : https://prove2.me/theorems/a1b138de-d7f8-5810-97c2-6868e6ea0734
-- title:
--   Differentiable Lines: differentiable At of lines
-- statement:
--   The Differentiable Lines construction uses the differentiable At of lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/DifferentiableAtOfLines.lean#L11-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/DifferentiableAtOfLines.lean#L11-L123

import Mathlib
import Definitions.hex_1f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRiemannExtensionAnalytic
import Definitions.hex_79.hex_be.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_DifferentiableAtOfLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DifferentiableLines
open Metric Filter Topology Set Complex
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.RiemannExtensionAnalytic
open scoped Real

theorem DifferentiableLines.differentiableAt_of_lines {k : ℕ} {U O : Set (Fin k → ℂ)} {g f : (Fin k → ℂ) → ℂ}
    (hU : IsOpen U) (hO : IsOpen O) (hg : DifferentiableOn ℂ g U) (hgO : ∀ t ∈ U, g t ≠ 0 → t ∈ O)
    (hf : DifferentiableOn ℂ f O)
    (hl : ∀ τ ∈ U, τ ∉ O → ∀ v : Fin k → ℂ, (∀ᶠ z : ℂ in 𝓝[≠] 0, τ + z • v ∈ O) →
      Tendsto (fun z : ℂ => f (τ + z • v)) (𝓝[≠] 0) (𝓝 (f τ)))
    {τ₀ : Fin k → ℂ} (hτ₀ : τ₀ ∈ U) (hne : ∀ r > 0, ∃ t ∈ ball τ₀ r, g t ≠ 0) : DifferentiableAt ℂ f τ₀ := by sorry
