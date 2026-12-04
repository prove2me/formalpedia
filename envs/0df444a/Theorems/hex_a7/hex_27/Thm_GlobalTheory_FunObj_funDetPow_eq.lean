-- Prove2me | Theorems.hex_a7.hex_27.Thm_GlobalTheory_FunObj_funDetPow_eq
-- name    : GlobalTheory.FunObj.funDetPow_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:57:54.661058+00:00
-- url     : https://prove2.me/theorems/a727b5b4-f4b3-54c9-be77-cbb5742c450c
-- title:
--   Fun Obj: fun Det Pow eq
-- statement:
--   The Fun Obj construction uses the fun Det Pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsFunForm.lean#L291-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsFunForm.lean#L291-L293

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistDualWeyl
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylLatticeExistsCofactorTwistDual
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationDualWeightInvolutive
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowActEquivariant
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker Formalism.GradedWeylDivisibility GlobalTheory.ValCmp
open GlobalTheory GlobalTheory.FunObj
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.FunObj.funDetPow_eq (h : GL (Fin n) K) (c : ℤ) :
    detPow K n h c = ((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det ^ c := by sorry
