-- Prove2me | Theorems.hex_85.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_chartRingZ_le_945426090768
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_chartRingZ_le_945426090768
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:26:41.563516+00:00
-- url     : https://prove2.me/theorems/8543e299-1d24-5f3a-aab7-b818e90cbf54
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite chart Ring Z le 945426090768: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite chart Ring Z le 945426
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite chart Ring Z le 945426090768 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite chart Ring Z le 945426090768 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L178-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L178-L188

import Mathlib
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionLatticeFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_chartRingZ_le_945426090768 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {x : Ω}
    (hx : x ∈ chartRingZ y c) : x ∈ fnField y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionLatticeFinite».«chartRingZ_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_chartRingZ_le_945426090768
