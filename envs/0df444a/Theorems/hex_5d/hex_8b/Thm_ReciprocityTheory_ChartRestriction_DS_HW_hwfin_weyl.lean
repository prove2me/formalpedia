-- Prove2me | Theorems.hex_5d.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hwfin_weyl
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.hwfin_weyl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:27:20.192188+00:00
-- url     : https://prove2.me/theorems/5d8b6146-1cf7-5404-8325-5b5e43c20d51
-- title:
--   HW: hwfin weyl
-- statement:
--   The HW construction uses the hwfin weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/Finrank.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/Finrank.lean#L16-L25

import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
import Definitions.hex_87.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Finrank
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.HW.hwfin_weyl {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) :
    (Module.finrank ℂ T.V : ℝ) =
      (∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b => a < b ∧ ε a = ε b),
        ((Λ + rhoC ε) a - (Λ + rhoC ε) b)) /
      ((∏ i ∈ Finset.range (Formalism.MainNotions.LocalBesselAndTopKernel.nPl ε), (i.factorial : ℝ)) *
        ∏ i ∈ Finset.range (Formalism.MainNotions.LocalBesselAndTopKernel.nMi ε), (i.factorial : ℝ)) := by sorry
