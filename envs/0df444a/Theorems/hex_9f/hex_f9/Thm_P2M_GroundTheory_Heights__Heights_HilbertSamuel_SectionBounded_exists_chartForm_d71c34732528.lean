-- Prove2me | Theorems.hex_9f.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_chartForm_d71c34732528
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_chartForm_d71c34732528
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:14:31.27663+00:00
-- url     : https://prove2.me/theorems/9ff9e837-4da4-4189-add4-78b42a910424
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded exists chart Form d71c34732528: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded exists chart Form d71c34732528
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded exists chart Form d71c34732528 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded exists chart Form d71c34732528 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L191-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L191-L207

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_c6.hex_2e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PSectionBoundedCountable
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_chartForm_d71c34732528 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (e : K → ℤ) {t : Ω}
    (ht : t * ∏ k, y ⟨k, c k⟩ ^ (-e k) ∈ chartRingZ y c) :
    ∃ (N δ : K → ℕ) (G : MRing ι), IsMultiHomog G δ ∧ (∀ k, (δ k : ℤ) = e k + N k) ∧
      aeval y G = t * ∏ k, y ⟨k, c k⟩ ^ N k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBounded».«exists_chartForm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_chartForm_d71c34732528
