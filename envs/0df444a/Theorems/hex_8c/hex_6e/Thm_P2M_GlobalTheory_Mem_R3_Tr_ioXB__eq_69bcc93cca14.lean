-- Prove2me | Theorems.hex_8c.hex_6e.Thm_P2M_GlobalTheory_Mem_R3_Tr_ioXB__eq_69bcc93cca14
-- name    : P2M_GlobalTheory_Mem_R3_Tr_ioXB__eq_69bcc93cca14
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T13:09:49.906388+00:00
-- url     : https://prove2.me/theorems/8c6ec90b-a8f3-5850-9286-7560decbec7e
-- title:
--   P2 M Global Theory Mem R3 Tr io XB  eq 69bcc93cca14: P2 M Global Theory Mem R3 Tr io XB  eq 69bcc93cca14
-- statement:
--   The P2 M Global Theory Mem R3 Tr io XB  eq 69bcc93cca14 construction uses the P2 M Global Theory Mem R3 Tr io XB  eq 69bcc93cca14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/BaseLevelRowSideTransport.lean#L152-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/BaseLevelRowSideTransport.lean#L152-L155

import Mathlib
import Definitions.hex_25.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeakCharInertPartRealAdelicDataTransport
import Definitions.hex_04.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinTypRepCast
import Definitions.hex_e5.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseLevelRowSideTransport
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
open Formalism.IndefR.RecTie Formalism.L2.Rows GlobalTheory.RealGeo
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {C : Cols B}
open GlobalTheory.Mem.R3.Tr
variable {a : Late B C} (c : Refill a) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL]
variable {A : FamIn a.D.what₂.LL G Pl0 T a.D.R.m} {R : RealDat a.D A Ks} {F : Face a.D A} {tupT : a.D.what₂.Tup → T}
  {hm : 0 < a.D.R.m} {hTop : TopMultH R}

theorem P2M_GlobalTheory_Mem_R3_Tr_ioXB__eq_69bcc93cca14 (l : Bool) (μ : a.D.what₂.Tup) (v : (toChainReal R F tupT hm hTop).CCX l μ) :
    ioXB' c l μ v = ((toChainReal R F tupT hm hTop).ioX l μ v).1 := by sorry

alias «GlobalTheory».«Mem».«R3».«Tr».«ioXB'_eq» := P2M_GlobalTheory_Mem_R3_Tr_ioXB__eq_69bcc93cca14
