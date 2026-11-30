-- Prove2me | Theorems.hex_49.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_isMultiHomog_sub_16bc8c65591c
-- name    : P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_isMultiHomog_sub_16bc8c65591c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:06:09.373574+00:00
-- url     : https://prove2.me/theorems/490d3330-6af8-515a-a3e6-d3eaf5552e77
-- title:
--   P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer is Multi Homog sub 16bc8c65591c: P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer is Multi Homog sub 16bc8c6559
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer is Multi Homog sub 16bc8c65591c construction uses the P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer is Multi Homog sub 16bc8c65591c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PBoundedSectionTransfer.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PBoundedSectionTransfer.lean#L26-L30

import Mathlib
import Definitions.hex_0b.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StBoundedSectionTransfer
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
import Theorems.hex_41.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_sub_665f79e9bd9f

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

theorem P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_isMultiHomog_sub_16bc8c65591c {f g : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f - g) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«BoundedSectionTransfer».«isMultiHomog_sub» := P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_isMultiHomog_sub_16bc8c65591c
