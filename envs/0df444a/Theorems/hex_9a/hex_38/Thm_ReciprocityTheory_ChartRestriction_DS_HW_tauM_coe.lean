-- Prove2me | Theorems.hex_9a.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tauM_coe
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.tauM_coe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:20:05.212336+00:00
-- url     : https://prove2.me/theorems/9a381523-15cf-5ecb-9ab0-0a0df434c33a
-- title:
--   HW: tau M coe
-- statement:
--   The HW construction uses the tau M coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/ModelTau.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/ModelTau.lean#L96-L97

import Definitions.hex_52.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelInner
import Definitions.hex_cf.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelGen
import Definitions.hex_c0.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelTau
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

theorem ReciprocityTheory.ChartRestriction.DS.HW.tauM_coe (ε : Fin n → Bool) (m : Fin n → ℤ) (k : KG ε) :
    ((tauM ε m k : unitary (MV ε m →L[ℂ] MV ε m)) : MV ε m →L[ℂ] MV ε m) = tauC ε m k := by sorry
