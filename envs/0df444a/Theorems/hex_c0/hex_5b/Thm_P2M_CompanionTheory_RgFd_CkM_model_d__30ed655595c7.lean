-- Prove2me | Theorems.hex_c0.hex_5b.Thm_P2M_CompanionTheory_RgFd_CkM_model_d__30ed655595c7
-- name    : P2M_CompanionTheory_RgFd_CkM_model_d__30ed655595c7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:02:27.462301+00:00
-- url     : https://prove2.me/theorems/c05b8085-ccb8-5c35-9763-5011fc456656
-- title:
--   P2 M Companion Theory Rg Fd Ck M model d  30ed655595c7: P2 M Companion Theory Rg Fd Ck M model d  30ed655595c7
-- statement:
--   The P2 M Companion Theory Rg Fd Ck M model d  30ed655595c7 construction uses the P2 M Companion Theory Rg Fd Ck M model d  30ed655595c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/FormalDegreeFormula/CkModel.lean#L147-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/FormalDegreeFormula/CkModel.lean#L147-L148

import Definitions.hex_fc.hex_83.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_ModelFunctionsMultiply
import Definitions.hex_c0.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelTau
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_37.hex_f1.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_CkModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgFd CompanionTheory.RgFd.CkM
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}

theorem P2M_CompanionTheory_RgFd_CkM_model_d__30ed655595c7 {ε : Fin n → Bool} {m : Fin n → ℤ} (hm : NonnegDom ε m) :
    (modelKType ε hm).dτ = dTau ε m := by sorry

alias «CompanionTheory».«RgFd».«CkM».«model_dτ» := P2M_CompanionTheory_RgFd_CkM_model_d__30ed655595c7
