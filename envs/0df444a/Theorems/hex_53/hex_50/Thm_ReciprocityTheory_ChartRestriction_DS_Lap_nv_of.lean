-- Prove2me | Theorems.hex_53.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_nv_of
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.nv_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:24:31.037042+00:00
-- url     : https://prove2.me/theorems/535098d3-6f7a-5256-a308-d83609d1e90b
-- title:
--   Lap: nv of
-- statement:
--   The Lap construction uses the nv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ParitySignEqGapSign.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ParitySignEqGapSign.lean#L18-L28

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_6b.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_ParEpsQOf
import Definitions.hex_f5.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_GapStep
import Definitions.hex_10.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_GapBigLap
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Definitions.hex_3b.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ParitySignEqGapSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS

theorem ReciprocityTheory.ChartRestriction.DS.Lap.nv_of (hI : Base.StepIBaseStatement) (hS : StepStatement) (hIS : S0.IntSStatement)
    (hDD : DecDerivStatement) : NVStatement := by sorry
