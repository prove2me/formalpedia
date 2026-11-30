-- Prove2me | Theorems.hex_c0.hex_a9.Thm_Formalism_MainNotions_G_TopChoiceBounds_tops_choice_holds
-- name    : Formalism.MainNotions.G.TopChoiceBounds.tops_choice_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:55:20.476464+00:00
-- url     : https://prove2.me/theorems/c0a9030d-ea1f-53da-85db-3b34e00eefa9
-- title:
--   Top Choice Bounds: tops choice holds
-- statement:
--   The Top Choice Bounds construction uses the tops choice holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L2886-L2890
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L2886-L2890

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
open Formalism.G0

theorem Formalism.MainNotions.G.TopChoiceBounds.tops_choice_holds (X : Inst D L) (Lb : ℕ) (hL : L2 D L.sc ≤ Lb)
    (hn : (D.R.n : ℝ) ≤ L.sc.x ^ (hG L.sc + L.sc.eps / 8)) (hδ : L.sc.delta1 ≤ 1 / 10)
    (h3 : ∀ n' : ℕ, L.sc.x ^ (L.sc.eps / 4) ≤ (n' : ℝ) → 3 * Gp L.sc ≤ n') :
    CornerGLContinuity.BadPrimeBound D L X ((Lb : ℝ) * 2 ^ Lb + 2 ^ Lb + 2) := by sorry
