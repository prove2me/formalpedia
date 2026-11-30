-- Prove2me | Theorems.hex_7f.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_aeval_div_mem_14be7ad486f7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_aeval_div_mem_14be7ad486f7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:28:29.552497+00:00
-- url     : https://prove2.me/theorems/7fa3f8fd-bb8a-55df-b7ec-e447877cfed7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section aeval div mem 14be7ad486f7: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section aeval div mem 14be7ad486f7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section aeval div mem 14be7ad486f7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section aeval div mem 14be7ad486f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L136-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L136-L154

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
variable (y)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_aeval_div_mem_14be7ad486f7 (c : ∀ k, ι k) {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) :
    aeval y g / ∏ k, y ⟨k, c k⟩ ^ d k ∈ chartRingZ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«aeval_div_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_aeval_div_mem_14be7ad486f7
