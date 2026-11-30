-- Prove2me | Theorems.hex_9a.hex_5a.Thm_GlobalTheory_FockSeq_emb_injective
-- name    : GlobalTheory.FockSeq.emb_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:59:43.767529+00:00
-- url     : https://prove2.me/theorems/9a5a8ace-28f2-4d4d-abe2-bf69dd25af29
-- title:
--   Fock Seq: emb injective
-- statement:
--   The Fock Seq construction uses the emb injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L59-L66

import Mathlib
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockSeq
open MvPolynomial GlobalTheory.FockAlg
variable {σ : Type}
variable [DecidableEq σ]

theorem GlobalTheory.FockSeq.emb_injective : Function.Injective (emb σ) := by sorry
