-- Prove2me | Theorems.hex_65.hex_76.Thm_PositivityTheory_RgFd_CkM_vsp_diag
-- name    : PositivityTheory.RgFd.CkM.vsp_diag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:02:27.227073+00:00
-- url     : https://prove2.me/theorems/65766ff5-0ded-5abf-854c-f1eeec36f6ca
-- title:
--   Ck M: vsp diag
-- statement:
--   The Ck M construction uses the vsp diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/FormalDegreeFormula/CkModel.lean#L50-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/FormalDegreeFormula/CkModel.lean#L50-L63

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

theorem PositivityTheory.RgFd.CkM.vsp_diag {ε : Fin n → Bool} {m : Fin n → ℤ} (hm : NonnegDom ε m) {f : KG ε → ℂ} (hf : f ∈ Vsp ε m)
    (y : KG ε) (d : Fin n → ℂ) (hy : toMK y = diagonal d) (x : KG ε) :
    f (y * x) = (∏ a, d a ^ (m a).toNat) * f x := by sorry
