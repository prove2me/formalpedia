-- Prove2me | Theorems.hex_9e.hex_ce.Thm_GlobalTheory_CMVal_ObjModel_val_rat_one
-- name    : GlobalTheory.CMVal.ObjModel.val_rat_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:57:01.663013+00:00
-- url     : https://prove2.me/theorems/9ecec59d-7b9b-5d5c-a097-4558c63b40e7
-- title:
--   Obj Model: val rat one
-- statement:
--   The Obj Model construction uses the val rat one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L456-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L456-L459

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
open GlobalTheory.CMVal.ValEx Rat.HeightOneSpectrum

theorem GlobalTheory.CMVal.ObjModel.val_rat_one (p : HeightOneSpectrum (𝓞 ℚ)) {n : ℕ} (h : ¬ (primesEquiv p : ℕ) ∣ n) : p.valuation ℚ (n : ℚ) = 1 := by sorry
