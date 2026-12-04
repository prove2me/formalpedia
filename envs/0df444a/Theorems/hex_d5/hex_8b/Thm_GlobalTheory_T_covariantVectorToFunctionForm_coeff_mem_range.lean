-- Prove2me | Theorems.hex_d5.hex_8b.Thm_GlobalTheory_T_covariantVectorToFunctionForm_coeff_mem_range
-- name    : GlobalTheory.T.covariantVectorToFunctionForm_coeff_mem_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:49:19.284151+00:00
-- url     : https://prove2.me/theorems/d58b7cb0-a07e-520a-b723-c816153cc7cb
-- title:
--   T: covariant Vector To Function Form coeff mem range
-- statement:
--   The T construction uses the covariant Vector To Function Form coeff mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CovariantVectorToFunctionFormCoeffMemRangeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CovariantVectorToFunctionFormCoeffMemRangeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_10.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CovariantVectorToFunctionFormCoeffMemRange
import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_00.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReprMemOfCoeff
import Definitions.hex_25.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CovariantVectorToFunctionFormCoeffMemRangeStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.covariantVectorToFunctionForm_coeff_mem_range : ∀ {ι : Type} [Fintype ι] {n : ℕ} (σ : ι → Formalism.BasicNotions.DomWeight n) {L : Type} [Field L] (κ : L →+* ℂ), GlobalTheory.FunObj.ReadOK σ → ∀ (F : VV ℂ σ), (∀ m, MvPolynomial.coeff m F.1 ∈ Set.range κ) → ∀ m, MvPolynomial.coeff m (GlobalTheory.FunObj.funOf σ F).1 ∈ Set.range κ := by sorry
