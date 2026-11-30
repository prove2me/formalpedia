-- Prove2me | Theorems.hex_c3.hex_55.Thm_GlobalTheory_T_not_summable_inv_primes_congr_neg_one
-- name    : GlobalTheory.T.not_summable_inv_primes_congr_neg_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:01:01.602424+00:00
-- url     : https://prove2.me/theorems/c355c7ca-ca22-5edb-b2be-9e4767441be5
-- title:
--   T: not summable inv primes congr neg one
-- statement:
--   The T construction uses the not summable inv primes congr neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NotSummableInvPrimesCongrNegOneStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NotSummableInvPrimesCongrNegOneStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ee.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NotSummableInvPrimesCongrNegOne
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_35.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NotSummableInvPrimesCongrNegOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.not_summable_inv_primes_congr_neg_one : ∀ M : ℕ, 0 < M → ¬ Summable fun p : ℕ => if p.Prime ∧ (p : ZMod M) = -1 then (1 : ℝ) / p else 0 := by sorry
