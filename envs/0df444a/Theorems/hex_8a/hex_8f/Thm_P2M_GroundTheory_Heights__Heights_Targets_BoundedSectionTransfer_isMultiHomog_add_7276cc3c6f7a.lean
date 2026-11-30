-- Prove2me | Theorems.hex_8a.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_isMultiHomog_add_7276cc3c6f7a
-- name    : P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_isMultiHomog_add_7276cc3c6f7a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:06:04.303456+00:00
-- url     : https://prove2.me/theorems/8a8f7829-ffdd-5332-8825-0908d26aacde
-- title:
--   P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer is Multi Homog add 7276cc3c6f7a: P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer is Multi Homog add 7276cc3c6f
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer is Multi Homog add 7276cc3c6f7a construction uses the P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer is Multi Homog add 7276cc3c6f7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PBoundedSectionTransfer.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PBoundedSectionTransfer.lean#L18-L24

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

theorem P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_isMultiHomog_add_7276cc3c6f7a {f g : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f + g) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«BoundedSectionTransfer».«isMultiHomog_add» := P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_isMultiHomog_add_7276cc3c6f7a
