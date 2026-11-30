-- Prove2me | Theorems.hex_5b.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_pow_6b433dca7f3d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_pow_6b433dca7f3d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:12:36.124127+00:00
-- url     : https://prove2.me/theorems/5bedba29-4ddf-4688-a893-ffbd9a13460c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog pow 6b433dca7f3d: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog pow 6b433dca7f3d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog pow 6b433dca7f3d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog pow 6b433dca7f3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L92-L98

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_pow_6b433dca7f3d {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (n : ℕ) :
    IsMultiHomog (f ^ n) (n • a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBounded».«homog_pow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_pow_6b433dca7f3d
