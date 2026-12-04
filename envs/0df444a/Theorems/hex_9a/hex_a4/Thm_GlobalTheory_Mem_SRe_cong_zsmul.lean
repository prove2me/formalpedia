-- Prove2me | Theorems.hex_9a.hex_a4.Thm_GlobalTheory_Mem_SRe_cong_zsmul
-- name    : GlobalTheory.Mem.SRe.cong_zsmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:07:53.624572+00:00
-- url     : https://prove2.me/theorems/9aa40a5a-e3bd-5fd8-8bcb-21c2beeeed96
-- title:
--   SRe: cong zsmul
-- statement:
--   The SRe construction uses the cong zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsFixedBasisReductionMapConj.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsFixedBasisReductionMapConj.lean#L10-L18

import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodAtOfFixRed
import Definitions.hex_5b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFixedBasisReductionMapConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe

theorem GlobalTheory.Mem.SRe.cong_zsmul {V : Type*} [AddCommGroup V] (W : AddSubgroup V) {r g : ℕ} (u : Fin r → V)
    (hu : ∀ j, g • u j ∈ W) (a a' : Fin r → ℤ) (h : ∀ l, (a l : ZMod g) = a' l) :
    ∑ l, a l • u l - ∑ l, a' l • u l ∈ W := by sorry
