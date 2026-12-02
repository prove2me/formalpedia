-- Prove2me | Theorems.hex_83.hex_07.Thm_LateralTheory_E_CompositionGoal_goal_of
-- name    : LateralTheory.E.CompositionGoal.goal_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:16:29.872267+00:00
-- url     : https://prove2.me/theorems/8307fe22-b761-5315-aac6-f712501f31a7
-- title:
--   Composition Goal: goal of
-- statement:
--   The Composition Goal construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CompositionGoal.lean#L5-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CompositionGoal.lean#L5-L5

import Definitions.hex_3e.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanComparison
import Definitions.hex_c1.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_CompositionGoal
import Theorems.hex_cf.hex_22.Thm_LateralTheory_E_t_E3Cut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.CompositionGoal

theorem LateralTheory.E.CompositionGoal.goal_of : LateralTheory.E.SHExistsPf.Comp := by sorry
