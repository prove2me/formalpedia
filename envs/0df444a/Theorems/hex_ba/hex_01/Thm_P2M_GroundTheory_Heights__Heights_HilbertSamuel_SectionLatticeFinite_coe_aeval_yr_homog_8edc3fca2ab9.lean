-- Prove2me | Theorems.hex_ba.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_coe_aeval_yr_homog_8edc3fca2ab9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_coe_aeval_yr_homog_8edc3fca2ab9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:25:40.891514+00:00
-- url     : https://prove2.me/theorems/ba012b2b-9d23-5011-9eef-69e4675b4099
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite coe aeval yr homog 8edc3fca2ab9: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite coe aeval yr homog
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite coe aeval yr homog 8edc3fca2ab9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite coe aeval yr homog 8edc3fca2ab9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L212-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L212-L218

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
variable (y : (Σ k, ι k) → Ω) (c0 : ∀ k, ι k) (hc0 : ∀ k, y ⟨k, c0 k⟩ ≠ 0)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_coe_aeval_yr_homog_8edc3fca2ab9 {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) :
    ((aeval (yr y c0 hc0) g : fnField y) : Ω) = (∏ k, (y ⟨k, c0 k⟩)⁻¹ ^ d k) * aeval y g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionLatticeFinite».«coe_aeval_yr_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_coe_aeval_yr_homog_8edc3fca2ab9
