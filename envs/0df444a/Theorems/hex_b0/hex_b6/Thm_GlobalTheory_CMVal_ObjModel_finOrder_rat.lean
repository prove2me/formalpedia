-- Prove2me | Theorems.hex_b0.hex_b6.Thm_GlobalTheory_CMVal_ObjModel_finOrder_rat
-- name    : GlobalTheory.CMVal.ObjModel.finOrder_rat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:36:14.319144+00:00
-- url     : https://prove2.me/theorems/b0b6665a-84b1-5d22-9e65-e97a60d3dec3
-- title:
--   Obj Model: fin Order rat
-- statement:
--   The Obj Model construction uses the fin Order rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L466-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L466-L477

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

theorem GlobalTheory.CMVal.ObjModel.finOrder_rat (k : ℚˣ) (h : ∀ p : HeightOneSpectrum (𝓞 ℚ), p.valuation ℚ (k : ℚ) = 1) : IsOfFinOrder k := by sorry
