-- Prove2me | Theorems.hex_4b.hex_3e.Thm_GlobalTheory_Pst_LogExist_ev_logP
-- name    : GlobalTheory.Pst.LogExist.ev_logP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:34:34.723705+00:00
-- url     : https://prove2.me/theorems/4b3e40a6-0527-5cef-aef5-785589d73e57
-- title:
--   Log Exist: ev log P
-- statement:
--   The Log Exist construction uses the ev log P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLogOnePlusKerThetaDeRhamPlus.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLogOnePlusKerThetaDeRhamPlus.lean#L31-L34

import Mathlib
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLogOnePlusKerThetaDeRhamPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.LogExist
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Pst.LogExist.ev_logP {w : Per.AinfP l} (hw : w ∈ Per.kerP l) (n : ℕ) :
    Per.ev l n (logP hw) = Ideal.Quotient.mk _ (logSum w n) := by sorry
