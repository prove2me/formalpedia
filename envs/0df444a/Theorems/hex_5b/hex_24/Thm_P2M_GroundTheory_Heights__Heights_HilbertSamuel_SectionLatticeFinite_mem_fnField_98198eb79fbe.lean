-- Prove2me | Theorems.hex_5b.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_mem_fnField_98198eb79fbe
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_mem_fnField_98198eb79fbe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:25:42.7955+00:00
-- url     : https://prove2.me/theorems/5b24a8b3-19ea-5f05-95cc-e0f046e6ffe0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite mem fn Field 98198eb79fbe: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite mem fn Field 98198eb79fbe
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite mem fn Field 98198eb79fbe construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite mem fn Field 98198eb79fbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L165-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L165-L166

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_mem_fnField_98198eb79fbe (y : (Σ k, ι k) → Ω) {s : Ω} : s ∈ fnField y ↔ ∃ (d : K → ℕ) (g h : MRing ι),
    IsMultiHomog g d ∧ IsMultiHomog h d ∧ aeval y h ≠ 0 ∧ aeval y g = s * aeval y h := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionLatticeFinite».«mem_fnField» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_mem_fnField_98198eb79fbe
