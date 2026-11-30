-- Prove2me | Theorems.hex_8d.hex_00.Thm_Formalism_MainNotions_SelectionLemmas_Pf_order_numeric_bound_of_oldest
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.order_numeric_bound_of_oldest
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:44:55.847279+00:00
-- url     : https://prove2.me/theorems/8d00d164-eaeb-5e44-a4e0-976e16fea4a5
-- title:
--   Pf: order numeric bound of oldest
-- statement:
--   The Pf construction uses the order numeric bound of oldest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ThresholdPowerBoundOfCounts.lean#L95-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ThresholdPowerBoundOfCounts.lean#L95-L163

import Definitions.hex_fd.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ReflectionMemGlevCastSucc
import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace

theorem Formalism.MainNotions.SelectionLemmas.Pf.order_numeric_bound_of_oldest (C₀ : ℝ) (hOld : OldestLetterInSegment) : OrderNumericBound C₀ := by sorry
