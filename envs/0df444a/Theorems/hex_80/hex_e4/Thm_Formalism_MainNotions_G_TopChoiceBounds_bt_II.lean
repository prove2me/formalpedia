-- Prove2me | Theorems.hex_80.hex_e4.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_II
-- name    : Formalism.MainNotions.G.TopChoiceBounds.bt_II
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:52:31.86597+00:00
-- url     : https://prove2.me/theorems/80e47b6b-bdb2-5132-8293-e7ddc97ac868
-- title:
--   Top Choice Bounds: bt II
-- statement:
--   The Top Choice Bounds construction uses the bt II property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L3345-L3399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L3345-L3399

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

theorem Formalism.MainNotions.G.TopChoiceBounds.bt_II (X : Inst D L) (K : Consts) (hK : K.Nonneg) (Ce S Ce9 : ℝ) (H : bt_H D L K Ce S) (h90 : 0 ≤ Ce9) (p : ℕ)
    (t0 : HH D) (O : bt_O L X S p t0)
    (hNC : NplusF L.sc (addOrderOf (hP D p)) ≤ 40 * (Ce * Real.log L.sc.x) * (Nv X p t0 : ℝ))
    (hpp : (p : ℝ) < L.sc.p0 D.R.k) :
    ((⌈tIIf K L p (addOrderOf (hP D p)) (Nv X p t0)⌉₊ : ℕ) : ℝ) ≤
        bt_C K (rG L.sc) Ce9 * ((Nv X p t0 : ℝ) * (L.sc.a / p)) ∧
      (DIIf K L p (addOrderOf (hP D p)) : ℝ) ≤ bt_C K (rG L.sc) Ce9 * ((Nv X p t0 : ℝ) * (L.sc.a / p)) := by sorry
