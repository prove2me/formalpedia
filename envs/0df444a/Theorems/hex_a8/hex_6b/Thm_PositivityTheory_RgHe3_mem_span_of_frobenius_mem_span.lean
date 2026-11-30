-- Prove2me | Theorems.hex_a8.hex_6b.Thm_PositivityTheory_RgHe3_mem_span_of_frobenius_mem_span
-- name    : PositivityTheory.RgHe3.mem_span_of_frobenius_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:35:30.435125+00:00
-- url     : https://prove2.me/theorems/a86b067c-f73a-5efd-bf5a-e4aec7189646
-- title:
--   Rg He3: mem span of frobenius mem span
-- statement:
--   The Rg He3 construction uses the mem span of frobenius mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/FrobeniusSpanDescent/CasimirAndRootBounds.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/FrobeniusSpanDescent/CasimirAndRootBounds.lean#L88-L92

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
import Definitions.hex_63.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_FrobeniusSpanDescent_CasimirAndRootBounds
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

theorem PositivityTheory.RgHe3.mem_span_of_frobenius_mem_span : SqId → KIrrEx → Drop → Descent := by sorry
