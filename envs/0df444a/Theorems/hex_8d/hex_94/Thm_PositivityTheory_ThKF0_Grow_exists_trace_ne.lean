-- Prove2me | Theorems.hex_8d.hex_94.Thm_PositivityTheory_ThKF0_Grow_exists_trace_ne
-- name    : PositivityTheory.ThKF0.Grow.exists_trace_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:27:52.987035+00:00
-- url     : https://prove2.me/theorems/8d94a4f1-f437-5376-8a46-b880a88e000f
-- title:
--   Grow: exists trace ne
-- statement:
--   The Grow construction uses the exists trace ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowTr.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowTr.lean#L10-L26

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_a3.hex_19.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix Classical
open NumberField

theorem PositivityTheory.ThKF0.Grow.exists_trace_ne {F : Type} [Field F] [NumberField F] (x : mixedEmbedding.mixedSpace F) (hx : x ≠ 0) :
    ∃ y, Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (x * y) ≠ 0 := by sorry
