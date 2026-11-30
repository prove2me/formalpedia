-- Prove2me | Theorems.hex_7a.hex_0a.Thm_GlobalTheory_CMVal_ObjModel_hasSum_zero_of_two_le
-- name    : GlobalTheory.CMVal.ObjModel.hasSum_zero_of_two_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:17:54.862548+00:00
-- url     : https://prove2.me/theorems/7a0a558a-9e4b-51fc-a43c-d6a01e9a05a8
-- title:
--   Obj Model: has Sum zero of two le
-- statement:
--   The Obj Model construction uses the has Sum zero of two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L396-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L396-L402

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

theorem GlobalTheory.CMVal.ObjModel.hasSum_zero_of_two_le {φ : I → E →+* ℂ} {s : ℕ} (hs : 2 ≤ s) {κ : I → ℕ} {L : Set E} {S : ℂ → ℂ}
    (h : IsLatSum φ (2 * s) κ L S) : HasSum (fun q : modUnits L => term φ (2 * s) κ 0 q.1.out) (S 0) := by sorry
