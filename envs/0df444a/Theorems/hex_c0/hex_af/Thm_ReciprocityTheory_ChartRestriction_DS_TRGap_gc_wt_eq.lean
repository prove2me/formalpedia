-- Prove2me | Theorems.hex_c0.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gc_wt_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.gc_wt_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:40:47.856922+00:00
-- url     : https://prove2.me/theorems/c0afc4b9-f656-5b8a-9895-4a37b8122105
-- title:
--   TRGap: gc wt eq
-- statement:
--   The TRGap construction uses the gc wt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemHighestWeightSubIff.lean#L100-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemHighestWeightSubIff.lean#L100-L115

import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
import Definitions.hex_f1.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.gc_wt_eq (ε : Fin n → Bool) {s : Finset (Fin (n * n))} (hs : s ⊆ lfPhysModes ε) :
    fockWt ε s = rhoHol ε - rhoN ε + phSum (gcPh ε s) := by sorry
