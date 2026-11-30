-- Prove2me | Theorems.hex_7e.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_integral_ptInner_self_a661f0a447f4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_integral_ptInner_self_a661f0a447f4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:21.367117+00:00
-- url     : https://prove2.me/theorems/7eb0971c-6a32-4507-9eea-0960dd060c17
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Of Bergman integral pt Inner self a661f0a447f4: P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Of Bergman integral pt Inner sel
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Of Bergman integral pt Inner self a661f0a447f4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Of Bergman integral pt Inner self a661f0a447f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralOfBergman.lean#L192-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralOfBergman.lean#L192-L195

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M
open scoped ComplexConjugate InnerProductSpace ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.IntegralOfBergman
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
variable {L : HolLineBundle A}
variable [MeasurableSpace X] [BorelSpace X]
variable [CompactSpace X]
omit [BorelSpace X] [CompactSpace X]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_integral_ptInner_self_a661f0a447f4 (W : Weight L) (dV : SmoothVolume A) (n : ℕ) (s : Fin A.n → X → ℂ) :
    ∫ x, ptInner W n s s x ∂dV.μ = ((sectionL2NormSq W dV n s : ℝ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«IntegralOfBergman».«integral_ptInner_self» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_integral_ptInner_self_a661f0a447f4
