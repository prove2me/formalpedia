-- Prove2me | Theorems.hex_9e.hex_fd.Thm_GlobalTheory_FinTrace_stabilizer_equiv_locPart
-- name    : GlobalTheory.FinTrace.stabilizer_equiv_locPart
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:33:51.1784+00:00
-- url     : https://prove2.me/theorems/9efdd8ff-0aa1-5f21-b002-1a50ce87318a
-- title:
--   Fin Trace: stabilizer equiv loc Part
-- statement:
--   The Fin Trace construction uses the stabilizer equiv loc Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEquivLocPart.lean#L6-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEquivLocPart.lean#L6-L28

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_5b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEquivLocPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FinTrace

theorem GlobalTheory.FinTrace.stabilizer_equiv_locPart : ∀ (G : Type) [Group G] (H K : Subgroup G) (x : G),
    Nonempty (MulAction.stabilizer H (QuotientGroup.mk x : G ⧸ K) ≃ GlobalTheory.LKLoc.locPart H K x) := by sorry
