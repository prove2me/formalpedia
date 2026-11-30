-- Prove2me | Theorems.hex_4a.hex_9d.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_order_statement_of_frobenius
-- name    : Formalism.MainNotions.G.TopChoiceBounds.family_order_statement_of_frobenius
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:59:08.91785+00:00
-- url     : https://prove2.me/theorems/4a9dfcbf-b293-55da-b681-57b13257c683
-- title:
--   Top Choice Bounds: family order statement of frobenius
-- statement:
--   The Top Choice Bounds construction uses the family order statement of frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L4443-L4447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L4443-L4447

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions

theorem Formalism.MainNotions.G.TopChoiceBounds.family_order_statement_of_frobenius {eps : ℝ} (Fm : FamP eps) (C₄ : ℝ) (h4 : CornerGLContinuity.FamilyGlobalOrderEstimate Fm C₄)
    (hF : ∀ x (i : Fm.Ix x), CornerGLContinuity.FrobeniusClassCompatibility (Fm.D x i)) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, AuxBlock8.adm3 (Fm.D x i) (Fm.L x i) := by sorry
