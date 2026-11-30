-- Prove2me | Theorems.hex_8a.hex_fe.Thm_GlobalTheory_PrinTwo_DiffSpan_indicator_ball_shift
-- name    : GlobalTheory.PrinTwo.DiffSpan.indicator_ball_shift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:14.44573+00:00
-- url     : https://prove2.me/theorems/8afe38fb-6e9f-4577-b1d7-75b069c2ebb7
-- title:
--   Diff Span: indicator ball shift
-- statement:
--   The Diff Span construction uses the indicator ball shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L44-L48

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_43.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallIndicatorSmallerBallsSumStatement
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceSpanLeStableSubspace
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
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffSpan
open GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.DiffSpan.indicator_ball_shift (c y x : k) (r : kˣ) :
    (ball c r).indicator (1 : k → ℂ) (x + y) = (ball (c - y) r).indicator 1 x := by sorry
