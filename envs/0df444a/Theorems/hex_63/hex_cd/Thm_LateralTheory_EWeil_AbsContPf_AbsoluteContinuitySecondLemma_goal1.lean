-- Prove2me | Theorems.hex_63.hex_cd.Thm_LateralTheory_EWeil_AbsContPf_AbsoluteContinuitySecondLemma_goal1
-- name    : LateralTheory.EWeil.AbsContPf.AbsoluteContinuitySecondLemma.goal1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:33:54.065819+00:00
-- url     : https://prove2.me/theorems/63cd1f07-52d4-5a63-bc2a-bc48db1b77c9
-- title:
--   Absolute Continuity Second Lemma: goal1
-- statement:
--   The Absolute Continuity Second Lemma construction uses the goal1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsContPf.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsContPf.lean#L11-L12

import Definitions.hex_4d.hex_c6.Def_Development_EtaleCohomology_WeilConjectures_ContinCut
import Definitions.hex_e7.hex_4a.Def_Development_EtaleCohomology_WeilConjectures_AbsContPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsContPf
universe u v
open LateralTheory.EWeil.ContinCut
open LateralTheory.EWeil.AbsContPf.AbsoluteContinuitySecondLemma

theorem LateralTheory.EWeil.AbsContPf.AbsoluteContinuitySecondLemma.goal1 (l : ℕ) [Fact l.Prime] (a : ℤ_[l]) (q : ℚ_[l]) : ‖a • q‖ = ‖a‖ * ‖q‖ := by sorry
