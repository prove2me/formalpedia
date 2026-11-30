-- Prove2me | Theorems.hex_5c.hex_fc.Thm_P2M_PositivityTheory_RgFd_CkM_model_d__52999c3a4db4
-- name    : P2M_PositivityTheory_RgFd_CkM_model_d__52999c3a4db4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:02:46.753764+00:00
-- url     : https://prove2.me/theorems/5cfcf9d6-29e8-53c8-8e70-eb1e9c085a96
-- title:
--   P2 M Positivity Theory Rg Fd Ck M model d  52999c3a4db4: P2 M Positivity Theory Rg Fd Ck M model d  52999c3a4db4
-- statement:
--   The P2 M Positivity Theory Rg Fd Ck M model d  52999c3a4db4 construction uses the P2 M Positivity Theory Rg Fd Ck M model d  52999c3a4db4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/FormalDegreeFormula/CkModel.lean#L147-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/FormalDegreeFormula/CkModel.lean#L147-L148

import Definitions.hex_5e.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_ModelFunctionsMultiply
import Definitions.hex_c0.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelTau
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_36.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CkModel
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
open PositivityTheory PositivityTheory.RgFd PositivityTheory.RgFd.CkM
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}

theorem P2M_PositivityTheory_RgFd_CkM_model_d__52999c3a4db4 {ε : Fin n → Bool} {m : Fin n → ℤ} (hm : NonnegDom ε m) :
    (modelKType ε hm).dτ = dTau ε m := by sorry

alias «PositivityTheory».«RgFd».«CkM».«model_dτ» := P2M_PositivityTheory_RgFd_CkM_model_d__52999c3a4db4
