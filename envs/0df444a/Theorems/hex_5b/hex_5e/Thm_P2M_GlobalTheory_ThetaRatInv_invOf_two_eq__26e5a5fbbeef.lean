-- Prove2me | Theorems.hex_5b.hex_5e.Thm_P2M_GlobalTheory_ThetaRatInv_invOf_two_eq__26e5a5fbbeef
-- name    : P2M_GlobalTheory_ThetaRatInv_invOf_two_eq__26e5a5fbbeef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:18:26.540761+00:00
-- url     : https://prove2.me/theorems/5b5e87f3-4747-5c61-abe1-53db696ed791
-- title:
--   P2 M Global Theory Theta Rat Inv inv Of two eq  26e5a5fbbeef: P2 M Global Theory Theta Rat Inv inv Of two eq  26e5a5fbbeef
-- statement:
--   The P2 M Global Theory Theta Rat Inv inv Of two eq  26e5a5fbbeef construction uses the P2 M Global Theory Theta Rat Inv inv Of two eq  26e5a5fbbeef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormAdelicThetaSumSchroedingerRationalPairInvari.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormAdelicThetaSumSchroedingerRationalPairInvari.lean#L18-L22

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatVecIff
import Definitions.hex_7a.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormAdelicThetaSumSchroedingerRationalPairInvari
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ThetaRatInv

theorem P2M_GlobalTheory_ThetaRatInv_invOf_two_eq__26e5a5fbbeef {F : Type} [Field F] [NumberField F] [Invertible (2 : AF F)] :
    ⅟(2 : AF F) = algebraMap F (AF F) (1 / 2) := by sorry

alias «GlobalTheory».«ThetaRatInv».«invOf_two_eq'» := P2M_GlobalTheory_ThetaRatInv_invOf_two_eq__26e5a5fbbeef
