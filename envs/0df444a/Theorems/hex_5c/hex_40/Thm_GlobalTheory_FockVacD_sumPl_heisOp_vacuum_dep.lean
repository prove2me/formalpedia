-- Prove2me | Theorems.hex_5c.hex_40.Thm_GlobalTheory_FockVacD_sumPl_heisOp_vacuum_dep
-- name    : GlobalTheory.FockVacD.sumPl_heisOp_vacuum_dep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:41:47.262509+00:00
-- url     : https://prove2.me/theorems/5c40f14e-07c2-56af-9762-e8bb63c336a9
-- title:
--   Fock Vac D: sum Pl heis Op vacuum dep
-- statement:
--   The Fock Vac D construction uses the sum Pl heis Op vacuum dep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVacuumPiTensorHeisenbergFactorwiseSignature.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVacuumPiTensorHeisenbergFactorwiseSignature.lean#L15-L25

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_70.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiTensorSumFockHeisenbergISmulSignConjVacuum
import Definitions.hex_7e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumPiTensorHeisenbergFactorwiseSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
open GlobalTheory.HoweD
open GlobalTheory GlobalTheory.FockVacD

theorem GlobalTheory.FockVacD.sumPl_heisOp_vacuum_dep {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ι → ℕ}
    (c : ∀ w : ι, Matrix (Ix (P w) (Q w)) (Ix (R w) (S w)) ℂ) :
    sumPl (V := fun w : ι => Formalism.BasicNotions.TH.Pol (P w) (Q w) (R w) (S w))
        (fun w => heisOp (Complex.I • (Jm (P w) (Q w) * c w * Jm (R w) (S w))))
      (PiTensorProduct.tprod ℂ fun _ => 1) =
    Complex.I • sumPl (V := fun w : ι => Formalism.BasicNotions.TH.Pol (P w) (Q w) (R w) (S w))
        (fun w => heisOp (c w)) (PiTensorProduct.tprod ℂ fun _ => 1) := by sorry
