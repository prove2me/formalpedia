-- Prove2me | Theorems.hex_d0.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_mem_chartLatNm_2e36e0c8abab
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_mem_chartLatNm_2e36e0c8abab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:49:00.303457+00:00
-- url     : https://prove2.me/theorems/d0979248-87ec-534f-ae49-fa59f68a6083
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel mul mem chart Lat Nm 2e36e0c8abab: P2 M Ground Theory Heights  Heights Hilbert Samuel mul mem chart Lat Nm 2e36e0c8abab
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel mul mem chart Lat Nm 2e36e0c8abab construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel mul mem chart Lat Nm 2e36e0c8abab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfIntegralMul.lean#L125-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfIntegralMul.lean#L125-L132

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_4a.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsUnitApprox
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_13.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistMetric
import Definitions.hex_54.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfIntegralMul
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter NumberField Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_mem_chartLatNm_2e36e0c8abab {F : Type} [Field F] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (a : K → ℤ) (τ : ℕ)
    {θ : F} (hθ : IsIntegral ℤ θ) {s : Ω} (hs : s ∈ chartLatNm y a τ) :
    algebraMap F Ω θ * s ∈ chartLatNm y a τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«mul_mem_chartLatNm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_mem_chartLatNm_2e36e0c8abab
