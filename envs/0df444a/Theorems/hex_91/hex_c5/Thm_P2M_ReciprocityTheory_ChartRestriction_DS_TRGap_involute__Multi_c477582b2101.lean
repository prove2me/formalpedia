-- Prove2me | Theorems.hex_91.hex_c5.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_involute__Multi_c477582b2101
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_involute__Multi_c477582b2101
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:37.345134+00:00
-- url     : https://prove2.me/theorems/91c57718-084e-4523-89d6-14a1f4bb439d
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS TRGap involute  Multi c477582b2101: P2 M Reciprocity Theory Chart Restriction DS TRGap involute  Multi c477582b2101
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS TRGap involute  Multi c477582b2101 construction uses the P2 M Reciprocity Theory Chart Restriction DS TRGap involute  Multi c477582b2101 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteFfMapsTo.lean#L81-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteFfMapsTo.lean#L81-L87

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Definitions.hex_44.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteFfMapsTo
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_involute__Multi_c477582b2101 (p : ℕ) (v : Fin p → (Fin n × Fin n → ℂ)) :
    CliffordAlgebra.involute (ExteriorAlgebra.ιMulti ℂ p v) = ((-1 : ℂ) ^ p) • ExteriorAlgebra.ιMulti ℂ p v := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«TRGap».«involute_ιMulti» := P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_involute__Multi_c477582b2101
