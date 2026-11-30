-- Prove2me | Theorems.hex_50.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_parEps_qOf
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.parEps_qOf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:48:03.291455+00:00
-- url     : https://prove2.me/theorems/509dc9f1-e9ab-5052-ad23-573d05aa8f2f
-- title:
--   Lap: par Eps q Of
-- statement:
--   The Lap construction uses the par Eps q Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/InterlacingWalks/ParEpsQOf.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/InterlacingWalks/ParEpsQOf.lean#L7-L8

import Definitions.hex_52.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_GlueSt
import Definitions.hex_f1.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_Walk
import Definitions.hex_10.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_GapBigLap
import Definitions.hex_6b.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_ParEpsQOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap

theorem ReciprocityTheory.ChartRestriction.DS.Lap.parEps_qOf (k r : ℕ) (hk : 1 ≤ k) : qOf (parEps k r) = r + 1 := by sorry
