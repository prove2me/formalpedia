-- Prove2me | Theorems.hex_d2.hex_d4.Thm_LateralTheory_EWeil_AbsContPf_AbsoluteContinuityFirstLemma_goal1
-- name    : LateralTheory.EWeil.AbsContPf.AbsoluteContinuityFirstLemma.goal1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:33:33.268008+00:00
-- url     : https://prove2.me/theorems/d2d43142-61cb-58dd-b50f-50ba9fbdd847
-- title:
--   Absolute Continuity First Lemma: goal1
-- statement:
--   The Absolute Continuity First Lemma construction uses the goal1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsContPf.lean#L35-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsContPf.lean#L35-L50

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
open LateralTheory.EWeil.AbsContPf.AbsoluteContinuityFirstLemma

theorem LateralTheory.EWeil.AbsContPf.AbsoluteContinuityFirstLemma.goal1 (l : ℕ) [Fact l.Prime] (M : Type u) [AddCommGroup M] [Module ℤ_[l] M] [Module.Finite ℤ_[l] M]
    (φ : M →ₗ[ℤ_[l]] ℚ_[l]) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖φ m‖ ≤ C := by sorry
