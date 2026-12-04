-- Prove2me | Theorems.hex_5d.hex_bf.Thm_GlobalTheory_HoweD_sumPl_single_add_smul
-- name    : GlobalTheory.HoweD.sumPl_single_add_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:24:56.522636+00:00
-- url     : https://prove2.me/theorems/5dbf2d08-0dfe-5915-91c2-995d0f7f17b1
-- title:
--   Howe D: sum Pl single add smul
-- statement:
--   The Howe D construction uses the sum Pl single add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftSubmoduleComapStableSecondMember.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftSubmoduleComapStableSecondMember.lean#L18-L36

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_e2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEval
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_66.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneParameterSubgroupUnitaryOfRealPlaceLieAStatement
import Definitions.hex_0b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIndefiniteUnitaryLieAlgAddISmulEqStatement
import Definitions.hex_c4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftSubmoduleComapStableSecondMember
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD
open GlobalTheory GlobalTheory.HoweD

theorem GlobalTheory.HoweD.sumPl_single_add_smul {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (L : ∀ w, Module.End ℂ (V w)) (a : ι → ℂ) (w : ι) (hL : ∀ v, v ≠ w → L v = 0) :
    sumPl (fun v => L v + a v • (1 : Module.End ℂ (V v))) =
      atPl w (L w) + (∑ v, a v) • (1 : Module.End ℂ (⨂[ℂ] i, V i)) := by sorry
