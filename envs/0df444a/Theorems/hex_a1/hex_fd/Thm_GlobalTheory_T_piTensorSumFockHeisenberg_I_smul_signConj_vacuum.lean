-- Prove2me | Theorems.hex_a1.hex_fd.Thm_GlobalTheory_T_piTensorSumFockHeisenberg_I_smul_signConj_vacuum
-- name    : GlobalTheory.T.piTensorSumFockHeisenberg_I_smul_signConj_vacuum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:41:14.678528+00:00
-- url     : https://prove2.me/theorems/a1fd8e1f-60f1-5fbc-8f07-32a7cf0982bf
-- title:
--   T: pi Tensor Sum Fock Heisenberg I smul sign Conj vacuum
-- statement:
--   The T construction uses the pi Tensor Sum Fock Heisenberg I smul sign Conj vacuum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiTensorSumFockHeisenbergISmulSignConjVacuumStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiTensorSumFockHeisenbergISmulSignConjVacuumStatement.lean#L9-L13

import Mathlib
import Definitions.hex_70.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiTensorSumFockHeisenbergISmulSignConjVacuum
import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_e6.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiTensorSumFockHeisenbergISmulSignConjVacuumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.piTensorSumFockHeisenberg_I_smul_signConj_vacuum : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ} (c : ι → Matrix (Ix P Q) (Ix R S) ℂ),
    sumPl (V := fun _ : ι => Pol P Q R S) (fun w => heisOp (Complex.I • (Jm P Q * c w * Jm R S)))
      (PiTensorProduct.tprod ℂ fun _ => 1) =
    Complex.I • sumPl (V := fun _ : ι => Pol P Q R S) (fun w => heisOp (c w)) (PiTensorProduct.tprod ℂ fun _ => 1) := by sorry
