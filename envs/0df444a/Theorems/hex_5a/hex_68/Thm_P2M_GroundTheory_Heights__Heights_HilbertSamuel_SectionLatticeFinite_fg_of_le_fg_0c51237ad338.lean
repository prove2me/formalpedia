-- Prove2me | Theorems.hex_5a.hex_68.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_fg_of_le_fg_0c51237ad338
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_fg_of_le_fg_0c51237ad338
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:25:37.221437+00:00
-- url     : https://prove2.me/theorems/5a68de16-da06-59ff-b586-baa939cca0fe
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite fg of le fg 0c51237ad338: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite fg of le fg 0c51237ad338
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite fg of le fg 0c51237ad338 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite fg of le fg 0c51237ad338 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L17-L22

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
variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G']

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_fg_of_le_fg_0c51237ad338 {H H' : AddSubgroup G} (h : H ≤ H') (hH' : H'.FG) : H.FG := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionLatticeFinite».«fg_of_le_fg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_fg_of_le_fg_0c51237ad338
