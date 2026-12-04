-- Prove2me | Theorems.hex_63.hex_24.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TopClosed_besselNVG
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TopClosed.besselNVG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:52:10.163305+00:00
-- url     : https://prove2.me/theorems/6324431e-6d1a-5d20-a46c-cc62c84e15b4
-- title:
--   Top Closed: bessel NVG
-- statement:
--   The Top Closed construction uses the bessel NVG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/BesselVectors/Closed.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/BesselVectors/Closed.lean#L10-L10

import Definitions.hex_09.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_BesselNVGOfNv
import Definitions.hex_d8.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_Imports
import Definitions.hex_f5.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_FamilyGapImplicationHolds
import Definitions.hex_41.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_NVHTop
import Definitions.hex_2a.hex_8f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_Closed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TopClosed

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TopClosed.besselNVG : TopNV.BesselNVG := by sorry
