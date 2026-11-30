-- Prove2me | Theorems.hex_74.hex_48.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sub_le_mul_one_sub_and_mem_unit_interval
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sub_le_mul_one_sub_and_mem_unit_interval
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:45:55.883413+00:00
-- url     : https://prove2.me/theorems/74485985-df58-5fa4-905d-c5c4fa974e4a
-- title:
--   Pf: sub le mul one sub and mem unit interval
-- statement:
--   The Pf construction uses the sub le mul one sub and mem unit interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumMemLaSet.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumMemLaSet.lean#L109-L111

import Definitions.hex_5a.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FamilyDegreesAdmissible
import Definitions.hex_48.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumMemLaSet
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
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] {X : Dat n' r} {p K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.sub_le_mul_one_sub_and_mem_unit_interval {P c s : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs : s ≤ P) :
    s - c ≤ P * (1 - c) ∧ 0 ≤ P * (1 - c) ∧ P * (1 - c) ≤ 1 := by sorry
