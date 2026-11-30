-- Prove2me | Theorems.hex_89.hex_10.Thm_GlobalTheory_K5_DlogUniq_isUnit_xn
-- name    : GlobalTheory.K5.DlogUniq.isUnit_xn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:02:28.484965+00:00
-- url     : https://prove2.me/theorems/8910c9e8-c56f-58dd-a937-914f2e84cc05
-- title:
--   Dlog Uniq: is Unit xn
-- statement:
--   The Dlog Uniq construction uses the is Unit xn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivativeCyclotomicMul.lean#L131-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivativeCyclotomicMul.lean#L131-L134

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivativeCyclotomicMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial TrivSqZeroExt
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.DlogUniq
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.K5.DlogUniq.isUnit_xn (m : ℕ) : IsUnit (xn p (m + 1)) := by sorry
