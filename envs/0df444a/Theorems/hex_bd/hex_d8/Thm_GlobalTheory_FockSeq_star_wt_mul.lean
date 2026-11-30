-- Prove2me | Theorems.hex_bd.hex_d8.Thm_GlobalTheory_FockSeq_star_wt_mul
-- name    : GlobalTheory.FockSeq.star_wt_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:21:04.12802+00:00
-- url     : https://prove2.me/theorems/bdd80bd7-b032-5a3f-8956-83b16d2084ee
-- title:
--   Fock Seq: star wt mul
-- statement:
--   The Fock Seq construction uses the star wt mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L32-L36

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

theorem GlobalTheory.FockSeq.star_wt_mul (α : σ →₀ ℕ) : (starRingEnd ℂ) (wt α) * wt α = (mfact α : ℕ) := by sorry
