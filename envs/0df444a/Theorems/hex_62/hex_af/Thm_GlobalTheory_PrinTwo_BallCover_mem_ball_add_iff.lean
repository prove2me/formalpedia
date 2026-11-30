-- Prove2me | Theorems.hex_62.hex_af.Thm_GlobalTheory_PrinTwo_BallCover_mem_ball_add_iff
-- name    : GlobalTheory.PrinTwo.BallCover.mem_ball_add_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:35.076272+00:00
-- url     : https://prove2.me/theorems/62af0161-b177-41be-99d6-57f09399401f
-- title:
--   Ball Cover: mem ball add iff
-- statement:
--   The Ball Cover construction uses the mem ball add iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BallIndicatorSmallerBallsSum.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BallIndicatorSmallerBallsSum.lean#L34-L38

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_34.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallIndicatorSmallerBallsSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.BallCover
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.BallCover.mem_ball_add_iff (r : kˣ) (c t x : k) :
    x ∈ ball (c + t) r ↔ (QuotientAddGroup.mk (x - c) : k ⧸ ballGrp r) = QuotientAddGroup.mk t := by sorry
