-- Prove2me | Theorems.hex_d5.hex_2b.Thm_GlobalTheory_FockSeq_isFockIsometry_embedding
-- name    : GlobalTheory.FockSeq.isFockIsometry_embedding
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:06:57.024427+00:00
-- url     : https://prove2.me/theorems/d52b2c8b-1e10-4790-85ac-1fd45167e72d
-- title:
--   Fock Seq: is Fock Isometry embedding
-- statement:
--   The Fock Seq construction uses the is Fock Isometry embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L78-L84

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

theorem GlobalTheory.FockSeq.isFockIsometry_embedding : IsFockIP (emb σ) := by sorry
