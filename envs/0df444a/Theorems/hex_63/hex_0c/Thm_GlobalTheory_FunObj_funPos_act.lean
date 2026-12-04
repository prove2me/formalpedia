-- Prove2me | Theorems.hex_63.hex_0c.Thm_GlobalTheory_FunObj_funPos_act
-- name    : GlobalTheory.FunObj.funPos_act
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:51:09.400845+00:00
-- url     : https://prove2.me/theorems/630c20f4-d444-5eaf-acb6-b91cc460a15f
-- title:
--   Fun Obj: fun Pos act
-- statement:
--   The Fun Obj construction uses the fun Pos act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsFunForm.lean#L299-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsFunForm.lean#L299-L336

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

theorem GlobalTheory.FunObj.funPos_act (l : DomWeight n) (h : GL (Fin n) K) {f g : MP K n} (hf : f ∈ dualWeyl K n n l.natW)
    (hc : (genM K n).det ^ funExp l * g = cofAct K n f) :
    (genM K n).det ^ funExp l * (detPow K n (inside₂ K n h) l.dual.detShift •
        rowAct K ((inside₂ K n h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).transpose g) =
      cofAct K n (detPow K n h l.detShift • rowAct K ((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).transpose f) := by sorry
