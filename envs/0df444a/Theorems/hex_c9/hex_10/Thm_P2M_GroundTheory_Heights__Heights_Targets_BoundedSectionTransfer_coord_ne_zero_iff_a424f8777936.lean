-- Prove2me | Theorems.hex_c9.hex_10.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_coord_ne_zero_iff_a424f8777936
-- name    : P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_coord_ne_zero_iff_a424f8777936
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:16.46611+00:00
-- url     : https://prove2.me/theorems/c910d0a3-6153-52fa-b7fe-365aca389d7b
-- title:
--   P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer coord ne zero iff a424f8777936: P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer coord ne zero iff a424f8777936
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer coord ne zero iff a424f8777936 construction uses the P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer coord ne zero iff a424f8777936 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PBoundedSectionTransfer.lean#L147-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PBoundedSectionTransfer.lean#L147-L152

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

theorem P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_coord_ne_zero_iff_a424f8777936 {Ω Ω' : Type} [Field Ω] [Field Ω'] {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → Ω'}
    (hP : mCoordIdeal y' = mCoordIdeal y) (k : K) (i : ι k) : y ⟨k, i⟩ ≠ 0 ↔ y' ⟨k, i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«BoundedSectionTransfer».«coord_ne_zero_iff» := P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_coord_ne_zero_iff_a424f8777936
