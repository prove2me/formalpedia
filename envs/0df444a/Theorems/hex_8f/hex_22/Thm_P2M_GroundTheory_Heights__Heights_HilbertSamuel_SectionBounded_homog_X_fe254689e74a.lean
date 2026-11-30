-- Prove2me | Theorems.hex_8f.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_X_fe254689e74a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_X_fe254689e74a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:11:50.980916+00:00
-- url     : https://prove2.me/theorems/8f22468f-824d-58f1-84b9-aa25507908dc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog X fe254689e74a: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog X fe254689e74a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog X fe254689e74a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog X fe254689e74a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L71-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L71-L90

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_X_fe254689e74a [DecidableEq K] (p : Σ k, ι k) : IsMultiHomog (X p : MRing ι) (Pi.single p.1 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBounded».«homog_X» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_X_fe254689e74a
