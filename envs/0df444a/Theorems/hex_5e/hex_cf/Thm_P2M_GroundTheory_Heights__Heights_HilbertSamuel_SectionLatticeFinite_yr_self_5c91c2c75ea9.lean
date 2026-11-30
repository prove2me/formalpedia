-- Prove2me | Theorems.hex_5e.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_yr_self_5c91c2c75ea9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_yr_self_5c91c2c75ea9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:24:44.256219+00:00
-- url     : https://prove2.me/theorems/5ecf29de-b8f3-5cad-b81f-7690a73667da
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite yr self 5c91c2c75ea9: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite yr self 5c91c2c75ea9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite yr self 5c91c2c75ea9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite yr self 5c91c2c75ea9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L201-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L201-L202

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_yr_self_5c91c2c75ea9 (k : K) : yr y c0 hc0 ⟨k, c0 k⟩ = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionLatticeFinite».«yr_self» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_yr_self_5c91c2c75ea9
