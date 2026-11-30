-- Prove2me | Theorems.hex_84.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_coe_aeval_yr_3d817f9babfe
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_coe_aeval_yr_3d817f9babfe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:26:43.316129+00:00
-- url     : https://prove2.me/theorems/84baaae9-720a-5e72-8358-e756c6f87682
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite coe aeval yr 3d817f9babfe: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite coe aeval yr 3d817f9babfe
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite coe aeval yr 3d817f9babfe construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite coe aeval yr 3d817f9babfe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L205-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L205-L210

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
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_coe_aeval_yr_3d817f9babfe (g : MRing ι) :
    ((aeval (yr y c0 hc0) g : fnField y) : Ω) = aeval (fun p => y p / y ⟨p.1, c0 p.1⟩) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionLatticeFinite».«coe_aeval_yr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_coe_aeval_yr_3d817f9babfe
