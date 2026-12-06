-- Prove2me | Theorems.hex_8f.hex_c8.Thm_CompanionTheory_Exh_juxtP_of_fineUniq
-- name    : CompanionTheory.Exh.juxtP_of_fineUniq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:16:18.837506+00:00
-- url     : https://prove2.me/theorems/8fc8bb54-7478-538e-9637-29d34df012ae
-- title:
--   Exh: juxt P of fine Uniq
-- statement:
--   The Exh construction uses the juxt P of fine Uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/JuxtPOfFineUniq.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/JuxtPOfFineUniq.lean#L46-L48

import Definitions.hex_41.hex_dc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtWords
import Definitions.hex_43.hex_41.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtShl
import Definitions.hex_b4.hex_30.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtSwap
import Definitions.hex_62.hex_74.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtUniq
import Definitions.hex_67.hex_7e.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtDec
import Definitions.hex_48.hex_d4.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtPOfFineUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
open CompanionTheory CompanionTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem CompanionTheory.Exh.juxtP_of_fineUniq (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (hM : MidP k) (hR : RefineP k) (hS : SwapP k)
    (hC : CuspEmbP k) (hW : ShlP k) (hF : FineUniqP k) : JuxtP k := by sorry
