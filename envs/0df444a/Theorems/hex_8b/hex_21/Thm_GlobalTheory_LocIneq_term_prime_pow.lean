-- Prove2me | Theorems.hex_8b.hex_21.Thm_GlobalTheory_LocIneq_term_prime_pow
-- name    : GlobalTheory.LocIneq.term_prime_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:09:07.44485+00:00
-- url     : https://prove2.me/theorems/8b212b72-1088-5912-9c3c-f860f5718e39
-- title:
--   Loc Ineq: term prime pow
-- statement:
--   The Loc Ineq construction uses the term prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalPositivityEulerFactorPrime.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalPositivityEulerFactorPrime.lean#L13-L26

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_40.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootsNormLeOfBoundedTwoStepRecurrence
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpNormProductLeOne
import Definitions.hex_b7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoStepRecursionLocalEulerFactorsStatement
import Definitions.hex_f7.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalPositivityEulerFactorPrime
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
open GlobalTheory GlobalTheory.LocIneq

theorem GlobalTheory.LocIneq.term_prime_pow (b : ℕ → ℂ) (s : ℝ) (p : ℕ) (hp : p.Prime) (e : ℕ) :
    LSeries.term b ((1 + s : ℝ) : ℂ) (p ^ e) = b (p ^ e) * ((1 / (p : ℝ) ^ (1 + s) : ℝ) : ℂ) ^ e := by sorry
