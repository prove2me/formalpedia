-- Prove2me | Theorems.hex_70.hex_81.Thm_GlobalTheory_RowFun_coeff_funOf_mem_range
-- name    : GlobalTheory.RowFun.coeff_funOf_mem_range
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:14:27.030718+00:00
-- url     : https://prove2.me/theorems/7081ccc2-4637-5e75-a9a0-1fc8a3cd3896
-- title:
--   Row Fun: coeff fun Of mem range
-- statement:
--   The Row Fun construction uses the coeff fun Of mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CovariantVectorToFunctionFormCoeffMemRange.lean#L36-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CovariantVectorToFunctionFormCoeffMemRange.lean#L36-L71

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_00.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReprMemOfCoeff
import Definitions.hex_81.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BranchingPairingMemCoefficientField
import Definitions.hex_10.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CovariantVectorToFunctionFormCoeffMemRange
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
open GlobalTheory GlobalTheory.RowFun

theorem GlobalTheory.RowFun.coeff_funOf_mem_range {ι : Type} [Fintype ι] {n : ℕ} (σ : ι → Formalism.BasicNotions.DomWeight n) {L : Type}
    [Field L] (κ : L →+* ℂ) (hR : GlobalTheory.FunObj.ReadOK σ) (F : VV ℂ σ)
    (hF : ∀ m, MvPolynomial.coeff m F.1 ∈ Set.range κ) :
    ∀ m, MvPolynomial.coeff m (GlobalTheory.FunObj.funOf σ F).1 ∈ Set.range κ := by sorry
