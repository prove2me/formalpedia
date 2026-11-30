-- Prove2me | Theorems.hex_98.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_congr_710959e0169d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_congr_710959e0169d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:11:49.291442+00:00
-- url     : https://prove2.me/theorems/989aeb52-b490-5075-bdf1-7f3ec2ce5627
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog congr 710959e0169d: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog congr 710959e0169d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog congr 710959e0169d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog congr 710959e0169d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L17-L19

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_congr_710959e0169d {f : MRing ι} {a b : K → ℕ} (hf : IsMultiHomog f a) (h : ∀ k, a k = b k) :
    IsMultiHomog f b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBounded».«homog_congr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_congr_710959e0169d
