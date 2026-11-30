-- Prove2me | Theorems.hex_76.hex_f9.Thm_Formalism_MainNotions_SelectionLemmas_Pf_good_path_weight_of_top_count
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.good_path_weight_of_top_count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:28.291131+00:00
-- url     : https://prove2.me/theorems/76f974b3-0f4a-5485-89fd-35854915930f
-- title:
--   Pf: good path weight of top count
-- statement:
--   The Pf construction uses the good path weight of top count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/GoodPathWeightOfTopCount.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/GoodPathWeightOfTopCount.lean#L14-L15

import Definitions.hex_64.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DistAddTwoLeOfSameVec
import Definitions.hex_48.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ProdFromSelfEqOne
import Definitions.hex_77.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypOfTypical
import Definitions.hex_67.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfTopCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf.T

theorem Formalism.MainNotions.SelectionLemmas.Pf.good_path_weight_of_top_count (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) (h41 : TopCountLowerBounds 1088) : GoodPathWeight 1088 := by sorry
