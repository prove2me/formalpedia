-- Prove2me | Theorems.hex_a1.hex_b3.Thm_GlobalTheory_T_exists_absoluteValue_completeSpace_of_dvr
-- name    : GlobalTheory.T.exists_absoluteValue_completeSpace_of_dvr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:19:09.555983+00:00
-- url     : https://prove2.me/theorems/a1b3fd37-3d9c-4972-bbb3-03004f69483e
-- title:
--   T: exists absolute Value complete Space of dvr
-- statement:
--   The T construction uses the exists absolute Value complete Space of dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAbsoluteValueCompleteSpaceOfDvrStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAbsoluteValueCompleteSpaceOfDvrStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAbsoluteValueCompleteSpaceOfDvr
import Mathlib
import Definitions.hex_f7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAbsoluteValueCompleteSpaceOfDvrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_absoluteValue_completeSpace_of_dvr : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K], ∃ f : AbsoluteValue K ℝ, IsNonarchimedean f ∧ f.IsNontrivial ∧ (∀ x : K, f x ≤ 1 ↔ x ∈ Set.range (algebraMap R K)) ∧ CompleteSpace (WithAbs f) := by sorry
