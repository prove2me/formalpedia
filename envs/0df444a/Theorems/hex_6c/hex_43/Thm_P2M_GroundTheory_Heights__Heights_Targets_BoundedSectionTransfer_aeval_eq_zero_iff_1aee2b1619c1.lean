-- Prove2me | Theorems.hex_6c.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_aeval_eq_zero_iff_1aee2b1619c1
-- name    : P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_aeval_eq_zero_iff_1aee2b1619c1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:05:56.632425+00:00
-- url     : https://prove2.me/theorems/6c43fcf4-94f2-52cf-8e4c-cb544ac490b1
-- title:
--   P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer aeval eq zero iff 1aee2b1619c1: P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer aeval eq zero iff 1aee2b1619c1
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer aeval eq zero iff 1aee2b1619c1 construction uses the P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer aeval eq zero iff 1aee2b1619c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PBoundedSectionTransfer.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PBoundedSectionTransfer.lean#L46-L49

import Mathlib
import Definitions.hex_0b.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StBoundedSectionTransfer
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.BoundedSectionTransfer
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_aeval_eq_zero_iff_1aee2b1619c1 {Ω Ω' : Type} [Field Ω] [Field Ω'] {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → Ω'}
    (hP : mCoordIdeal y' = mCoordIdeal y) {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) :
    aeval y g = 0 ↔ aeval y' g = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«BoundedSectionTransfer».«aeval_eq_zero_iff» := P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_aeval_eq_zero_iff_1aee2b1619c1
