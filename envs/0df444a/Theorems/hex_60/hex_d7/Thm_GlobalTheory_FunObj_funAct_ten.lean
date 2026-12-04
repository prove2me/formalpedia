-- Prove2me | Theorems.hex_60.hex_d7.Thm_GlobalTheory_FunObj_funAct_ten
-- name    : GlobalTheory.FunObj.funAct_ten
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:57:52.718703+00:00
-- url     : https://prove2.me/theorems/60d71f9e-adce-5398-ae8e-b29e1e9b9276
-- title:
--   Fun Obj: fun Act ten
-- statement:
--   The Fun Obj construction uses the fun Act ten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsFunForm.lean#L269-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsFunForm.lean#L269-L283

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
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ}
variable {O : Type} [CommRing O] [Algebra O K]

theorem GlobalTheory.FunObj.funAct_ten (lam : ι → DomWeight n) (g : ι → GL (Fin n) K) (f : ι → MP K n) :
    actP lam g (ten f) = ten fun τ => detPow K n (g τ) (lam τ).detShift •
      rowAct K ((g τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).transpose (f τ) := by sorry
