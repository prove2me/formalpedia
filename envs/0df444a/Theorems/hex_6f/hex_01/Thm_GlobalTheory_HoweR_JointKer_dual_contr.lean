-- Prove2me | Theorems.hex_6f.hex_01.Thm_GlobalTheory_HoweR_JointKer_dual_contr
-- name    : GlobalTheory.HoweR.JointKer.dual_contr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:53:18.508827+00:00
-- url     : https://prove2.me/theorems/6f01c2fa-1927-59f9-a89a-28143bed8f02
-- title:
--   Joint Ker: dual contr
-- statement:
--   The Joint Ker construction uses the dual contr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemPiTensorSpanAllFactorsOfJointKernel.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemPiTensorSpanAllFactorsOfJointKernel.lean#L24-L35

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorProductDeterminesFactorClasses
import Definitions.hex_2c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanTprodOfCommuteAtEachPlace
import Definitions.hex_11.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPiTensorSpanAllFactorsOfJointKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.JointKer
variable {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]

theorem GlobalTheory.HoweR.JointKer.dual_contr (f : ∀ i, Module.Dual ℂ (V i)) (w : T) (ν : Module.Dual ℂ (V w)) (y : ⨂[ℂ] i, V i) :
    ν (GlobalTheory.TensorFactorUnique.contr f w y) =
      PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ (Function.update f w ν)) y := by sorry
