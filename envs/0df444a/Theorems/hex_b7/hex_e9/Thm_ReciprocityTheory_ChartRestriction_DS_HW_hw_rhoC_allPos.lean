-- Prove2me | Theorems.hex_b7.hex_e9.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hw_rhoC_allPos
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.hw_rhoC_allPos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:40:03.761953+00:00
-- url     : https://prove2.me/theorems/b7e9f3ce-acfa-5908-9578-b48279f0b6cb
-- title:
--   HW: hw rho C all Pos
-- statement:
--   The HW construction uses the hw rho C all Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/WeylBridge.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/WeylBridge.lean#L40-L52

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

theorem ReciprocityTheory.ChartRestriction.DS.HW.hw_rhoC_allPos (k : ℕ) (a : Fin k) :
    Formalism.REAL.rhoC (Formalism.MainNotions.S.allPos k) a = (((k : ℝ) - 1) - 2 * (a : ℕ)) / 2 := by sorry
