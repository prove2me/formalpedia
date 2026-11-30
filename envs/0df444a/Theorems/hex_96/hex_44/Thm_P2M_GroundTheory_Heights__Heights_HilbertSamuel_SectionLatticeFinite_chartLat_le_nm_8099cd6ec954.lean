-- Prove2me | Theorems.hex_96.hex_44.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_chartLat_le_nm_8099cd6ec954
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_chartLat_le_nm_8099cd6ec954
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:25:19.801292+00:00
-- url     : https://prove2.me/theorems/9644bdfc-2a32-53fd-b063-8b70d547cefe
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite chart Lat le nm 8099cd6ec954: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite chart Lat le nm 8099cd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite chart Lat le nm 8099cd6ec954 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite chart Lat le nm 8099cd6ec954 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L132-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L132-L133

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
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_chartLat_le_nm_8099cd6ec954 (y : (Σ k, ι k) → Ω) (a : K → ℤ) (τ : ℕ) : chartLat y a τ ≤ chartLatNm y a τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionLatticeFinite».«chartLat_le_nm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_chartLat_le_nm_8099cd6ec954
