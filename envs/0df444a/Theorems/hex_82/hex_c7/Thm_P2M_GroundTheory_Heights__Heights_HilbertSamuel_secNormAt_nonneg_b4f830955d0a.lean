-- Prove2me | Theorems.hex_82.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_secNormAt_nonneg_b4f830955d0a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_secNormAt_nonneg_b4f830955d0a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:11.213122+00:00
-- url     : https://prove2.me/theorems/82c741de-6c65-5ad2-b1db-2709b36ddb8d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel sec Norm At nonneg b4f830955d0a: P2 M Ground Theory Heights  Heights Hilbert Samuel sec Norm At nonneg b4f830955d0a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel sec Norm At nonneg b4f830955d0a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel sec Norm At nonneg b4f830955d0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsBoundedAtOfIsBoundedH.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsBoundedAtOfIsBoundedH.lean#L39-L43

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_27.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsBoundedAtOfIsBoundedH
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_secNormAt_nonneg_b4f830955d0a (y : (Σ k, ι k) → Ω) (A : HermLine ι) (τ : ℕ) (s : Ω) (z : (Σ k, ι k) → ℂ) :
    0 ≤ secNormAt y A τ s z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«secNormAt_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_secNormAt_nonneg_b4f830955d0a
