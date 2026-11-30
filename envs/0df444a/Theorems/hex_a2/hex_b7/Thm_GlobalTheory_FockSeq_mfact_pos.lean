-- Prove2me | Theorems.hex_a2.hex_b7.Thm_GlobalTheory_FockSeq_mfact_pos
-- name    : GlobalTheory.FockSeq.mfact_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:26:38.016628+00:00
-- url     : https://prove2.me/theorems/a2b7b536-5f93-55dc-967e-c9e7400ae38c
-- title:
--   Fock Seq: mfact pos
-- statement:
--   The Fock Seq construction uses the mfact pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L16-L18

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

theorem GlobalTheory.FockSeq.mfact_pos (α : σ →₀ ℕ) : 0 < mfact α := by sorry
