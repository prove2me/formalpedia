-- Prove2me | Theorems.hex_cc.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_exists_chart_9d1eb40238fb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_exists_chart_9d1eb40238fb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:01:10.922831+00:00
-- url     : https://prove2.me/theorems/cc5d9210-bd8e-5eae-a625-507c467dec07
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value exists chart 9d1eb40238fb: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value exists chart 9d1eb40238fb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value exists chart 9d1eb40238fb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value exists chart 9d1eb40238fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionPointValue.lean#L187-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionPointValue.lean#L187-L192

import Mathlib
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_2c.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionPointValue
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBounded
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionPointValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_exists_chart_9d1eb40238fb {y : (Σ k, ι k) → Ω} (hrel : IsRelevant (mCoordIdeal y)) :
    ∃ c : ∀ k, ι k, ∀ k, y ⟨k, c k⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionPointValue».«exists_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_exists_chart_9d1eb40238fb
