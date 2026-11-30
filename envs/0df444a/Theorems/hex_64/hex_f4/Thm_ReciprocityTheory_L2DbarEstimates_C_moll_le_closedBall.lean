-- Prove2me | Theorems.hex_64.hex_f4.Thm_ReciprocityTheory_L2DbarEstimates_C_moll_le_closedBall
-- name    : ReciprocityTheory.L2DbarEstimates.C.moll_le_closedBall
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T10:54:41.143644+00:00
-- url     : https://prove2.me/theorems/64f40595-05f3-5520-b7dd-8903bf50597c
-- title:
--   C: moll le closed Ball
-- statement:
--   The C construction uses the moll le closed Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/MollLeClosedBall.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/MollLeClosedBall.lean#L8-L23

import Definitions.hex_fd.hex_62.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_IntegralBumpProfOnePos
import Definitions.hex_be.hex_1e.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MollLeClosedBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.C
open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

theorem ReciprocityTheory.L2DbarEstimates.C.moll_le_closedBall (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ x z : V n,
      moll n t z ≤ C / volume.real (closedBall x t) := by sorry
