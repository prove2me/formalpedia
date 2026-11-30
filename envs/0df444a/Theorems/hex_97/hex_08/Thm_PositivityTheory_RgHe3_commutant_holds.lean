-- Prove2me | Theorems.hex_97.hex_08.Thm_PositivityTheory_RgHe3_commutant_holds
-- name    : PositivityTheory.RgHe3.commutant_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:30:52.002872+00:00
-- url     : https://prove2.me/theorems/9708a7ce-09de-5ae8-97dd-da480dd630ca
-- title:
--   Rg He3: commutant holds
-- statement:
--   The Rg He3 construction uses the commutant holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CommutantLemma/CommutantHolds.lean#L49-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CommutantLemma/CommutantHolds.lean#L49-L69

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_51.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CommutantLemma_CommutantHolds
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
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS CommutantSmoothMaps

theorem PositivityTheory.RgHe3.commutant_holds : Commutant := by sorry
