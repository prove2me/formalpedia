-- Prove2me | Theorems.hex_79.hex_2c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_good_path_weight_of_parts
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.good_path_weight_of_parts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:49:03.727137+00:00
-- url     : https://prove2.me/theorems/792c59db-325b-43cb-bbc6-acbe316182c0
-- title:
--   Pf: good path weight of parts
-- statement:
--   The Pf construction uses the good path weight of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/GoodPathWeightOfParts.lean#L31-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/GoodPathWeightOfParts.lean#L31-L55

import Definitions.hex_bb.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_AtypicalPathSmallWeight
import Definitions.hex_3b.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf.T

theorem Formalism.MainNotions.SelectionLemmas.Pf.good_path_weight_of_parts (C₀ : ℝ) (ha : PathWeightEqRank) (hT : LemT) (he : LetterDictionaryBounds C₀) : GoodPathWeight C₀ := by sorry
