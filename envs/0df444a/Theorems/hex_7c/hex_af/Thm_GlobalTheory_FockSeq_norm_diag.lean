-- Prove2me | Theorems.hex_7c.hex_af.Thm_GlobalTheory_FockSeq_norm_diag
-- name    : GlobalTheory.FockSeq.norm_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:04:27.651163+00:00
-- url     : https://prove2.me/theorems/7caf7b8d-25af-4edd-bc14-cc4584b6911b
-- title:
--   Fock Seq: norm diag
-- statement:
--   The Fock Seq construction uses the norm diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L99-L104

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
omit [DecidableEq σ]

theorem GlobalTheory.FockSeq.norm_diag (c : (σ →₀ ℕ) → ℂ) (hc : ∀ α, ‖c α‖ = 1) (x : L2 σ) : ‖diag c hc x‖ = ‖x‖ := by sorry
