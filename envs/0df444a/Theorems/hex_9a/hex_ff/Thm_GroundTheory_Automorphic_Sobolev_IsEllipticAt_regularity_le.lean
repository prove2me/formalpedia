-- Prove2me | Theorems.hex_9a.hex_ff.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_regularity_le
-- name    : GroundTheory.Automorphic.Sobolev.IsEllipticAt.regularity_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:31:06.784807+00:00
-- url     : https://prove2.me/theorems/9afffe2f-689a-4c69-874a-47e8bb3c89c1
-- title:
--   Is Elliptic At: regularity le
-- statement:
--   The Is Elliptic At construction uses the regularity le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticSmooth.lean#L241-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticSmooth.lean#L241-L312

import Mathlib
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GroundTheory.Automorphic.Sobolev.IsEllipticAt.regularity_le {T : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)} {m : ℕ} {x₀ : E}
    (hT : IsEllipticAt T m x₀) (hm : 1 ≤ m) :
    ∃ δ > 0, ∀ δ' ∈ Set.Ioc 0 δ, ∀ (u : 𝓢'(E, ℂ)) (s₀ : ℝ), MemSobolev s₀ 2 u → ∀ F : 𝓢'(E, ℂ),
      (∀ t, MemSobolev t 2 F) → Distribution.IsVanishingOn (T u - F) (Metric.ball x₀ δ') →
      ∀ ψ : 𝓢(E, ℂ), tsupport (ψ : E → ℂ) ⊆ Metric.ball x₀ δ' →
        ∀ t, MemSobolev t 2 (smulLeftCLM ℂ (ψ : E → ℂ) u) := by sorry
