-- Prove2me | Theorems.hex_5b.hex_3a.Thm_P2M_GlobalTheory_WeilM_SplitModel_g__val_ae641bbce20e
-- name    : P2M_GlobalTheory_WeilM_SplitModel_g__val_ae641bbce20e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:28:02.049396+00:00
-- url     : https://prove2.me/theorems/5b3a44d8-9c56-5243-9b0e-6b17d9837180
-- title:
--   P2 M Global Theory Weil M Split Model g  val ae641bbce20e: P2 M Global Theory Weil M Split Model g  val ae641bbce20e
-- statement:
--   The P2 M Global Theory Weil M Split Model g  val ae641bbce20e construction uses the P2 M Global Theory Weil M Split Model g  val ae641bbce20e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L66-L67

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal Classical
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SplitModel
variable {K : Type} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem P2M_GlobalTheory_WeilM_SplitModel_g__val_ae641bbce20e (J : Matrix ι ι (K × K)) (g : UG (sw K) J) :
    ((g₁ J g : GL ι K) : Matrix ι ι K) = ((g : GL ι (K × K)) : Matrix ι ι (K × K)).map Prod.fst := by sorry

alias «GlobalTheory».«WeilM».«SplitModel».«g₁_val» := P2M_GlobalTheory_WeilM_SplitModel_g__val_ae641bbce20e
