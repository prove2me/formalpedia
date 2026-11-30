-- Prove2me | Theorems.hex_53.hex_ed.Thm_PositivityTheory_RgHe3_DiscreteSeriesData_npq_le
-- name    : PositivityTheory.RgHe3.DiscreteSeriesData.npq_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:50:45.581599+00:00
-- url     : https://prove2.me/theorems/53ed5c89-f51b-51e9-95fe-78ab894e181c
-- title:
--   Discrete Series Data: npq le
-- statement:
--   The Discrete Series Data construction uses the npq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/DiscreteSeriesData/DiscreteSeriesDataHolds.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/DiscreteSeriesData/DiscreteSeriesDataHolds.lean#L22-L30

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_f6.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Arbitrary
import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_ef.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_DiscreteSeriesData_DiscreteSeriesDataHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.DiscreteSeriesData

theorem PositivityTheory.RgHe3.DiscreteSeriesData.npq_le {n : ℕ} (ε : Fin n → Bool) : (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) ≤ (n : ℝ) ^ 3 := by sorry
