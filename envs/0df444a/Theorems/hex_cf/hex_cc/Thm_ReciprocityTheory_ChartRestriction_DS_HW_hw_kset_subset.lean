-- Prove2me | Theorems.hex_cf.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hw_kset_subset
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.hw_kset_subset
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:18:50.428492+00:00
-- url     : https://prove2.me/theorems/cfccbc1e-8f8c-5519-8a8c-d46ef0d825e8
-- title:
--   HW: hw kset subset
-- statement:
--   The HW construction uses the hw kset subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/WeylBridge.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/WeylBridge.lean#L29-L35

import Definitions.hex_63.hex_57.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_WeylForK
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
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

theorem ReciprocityTheory.ChartRestriction.DS.HW.hw_kset_subset {n : ℕ} (ε : Fin n → Bool) : Formalism.REAL.Kset ε ⊆ Formalism.MainNotions.S.UJset ε := by sorry
