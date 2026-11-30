-- Prove2me | Theorems.hex_c6.hex_e8.Thm_GlobalTheory_CMVal_ObjModel_hasSum_smul
-- name    : GlobalTheory.CMVal.ObjModel.hasSum_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:01:45.392164+00:00
-- url     : https://prove2.me/theorems/c6e8dd90-bcca-5de3-ae24-f3acd4fed7b8
-- title:
--   Obj Model: has Sum smul
-- statement:
--   The Obj Model construction uses the has Sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L173-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L173-L194

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_f2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfVal
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.ObjModel
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} [Fintype I]

theorem GlobalTheory.CMVal.ObjModel.hasSum_smul [IsTotallyComplex E] {φ : I → E →+* ℂ} (h : IsCMType φ) {s : ℕ} {κ : I → ℕ} {L L' : Set E} (a : Eˣ)
    (hL : ∀ x, (a : E) * x ∈ L' ↔ x ∈ L) {σ S : ℂ} (hS : HasSum (fun q : modUnits L => term φ (2 * s) κ σ q.1.out) S) :
    HasSum (fun q : modUnits L' => term φ (2 * s) κ σ q.1.out) (term φ (2 * s) κ σ a * S) := by sorry
