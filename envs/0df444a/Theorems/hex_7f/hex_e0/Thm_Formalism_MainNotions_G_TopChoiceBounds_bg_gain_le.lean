-- Prove2me | Theorems.hex_7f.hex_e0.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_gain_le
-- name    : Formalism.MainNotions.G.TopChoiceBounds.bg_gain_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:41:37.994344+00:00
-- url     : https://prove2.me/theorems/7fe0310e-7aaa-4e4f-b4b2-68df17ec909d
-- title:
--   Top Choice Bounds: bg gain le
-- statement:
--   The Top Choice Bounds construction uses the bg gain le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L1520-L1584
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L1520-L1584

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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.G.TopChoiceBounds.bg_gain_le (X : Inst D L) (K : Consts) (a b : HH D → ℤ) (p : ℕ) (VV' : Finset (HH D))
    (hV : VV' ⊆ VV X K a b p) :
    ∑ j ∈ SizeData₂.lifts D, gainP X K a b p j ≤
      (∑ j ∈ SizeData₂.lifts D,
        ((∑ t0 ∈ VV', max (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0)) +
          (∑ t0 ∈ VV X K a b p \ VV', max (g0 X K a b p j t0) 0) +
          ∑ t0 ∈ reps X p \ VV X K a b p, max (g0 X K a b p j t0) 0)) +
      ((∑ t0 ∈ VV X K a b p \ VV', ⌈Sv X K a b p t0⌉.toNat : ℕ) : ℝ) := by sorry
