-- Prove2me | Theorems.hex_81.hex_db.Thm_Formalism_MainNotions_G_TopChoiceBounds_bad_orbit_prob_eq_conditional
-- name    : Formalism.MainNotions.G.TopChoiceBounds.bad_orbit_prob_eq_conditional
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:36:25.215193+00:00
-- url     : https://prove2.me/theorems/81db4ed5-54bb-58de-b922-7274cd7e9783
-- title:
--   Top Choice Bounds: bad orbit prob eq conditional
-- statement:
--   The Top Choice Bounds construction uses the bad orbit prob eq conditional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L2352-L2409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L2352-L2409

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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D}
open Classical

theorem Formalism.MainNotions.G.TopChoiceBounds.bad_orbit_prob_eq_conditional (X : Inst D L) (δ : ℝ) (h t : HH D) :
    ∃ i₀ < addOrderOf h,
      (∑ T : Finset (HH D), if t ∈ T ∧ J.BadOrb X h t T then UnusedSlot33.bern δ T else 0) =
        δ * Formalism.G0.condProbAt (addOrderOf h) δ i₀ (fun S => ¬ Formalism.G0.GoodOrbitIntervalTileCondition (addOrderOf h) S (L2 D L.sc)
          (KG L.sc) (rG L.sc) (goodU L.sc.delta1) (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x) (Gp L.sc) (N1 L.sc)) := by sorry
