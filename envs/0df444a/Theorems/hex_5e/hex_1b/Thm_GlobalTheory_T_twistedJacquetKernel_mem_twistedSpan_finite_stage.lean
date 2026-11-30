-- Prove2me | Theorems.hex_5e.hex_1b.Thm_GlobalTheory_T_twistedJacquetKernel_mem_twistedSpan_finite_stage
-- name    : GlobalTheory.T.twistedJacquetKernel_mem_twistedSpan_finite_stage
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:53:47.212756+00:00
-- url     : https://prove2.me/theorems/5e1b2de1-571d-4851-91c3-af4fee017c97
-- title:
--   T: twisted Jacquet Kernel mem twisted Span finite stage
-- statement:
--   The T construction uses the twisted Jacquet Kernel mem twisted Span finite stage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistedJacquetKernelMemTwistedSpanFiniteStageStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistedJacquetKernelMemTwistedSpanFiniteStageStatement.lean#L6-L7

import Mathlib
import Definitions.hex_5e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedJacquetKernelMemTwistedSpanFiniteStage
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_c2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedJacquetKernelMemTwistedSpanFiniteStageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twistedJacquetKernel_mem_twistedSpan_finite_stage : ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) (U : Subgroup G) (N : ℕ → Set G), Monotone N → (∀ y ∈ U, ∃ m, y ∈ N m) → ∀ v ∈ twKer π U 1, ∃ m, v ∈ aug π (N m) (fun _ => 1) := by sorry
