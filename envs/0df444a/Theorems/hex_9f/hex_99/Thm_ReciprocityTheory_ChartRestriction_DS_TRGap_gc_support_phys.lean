-- Prove2me | Theorems.hex_9f.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gc_support_phys
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.gc_support_phys
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:40:43.037409+00:00
-- url     : https://prove2.me/theorems/9f9947c5-ef9f-5ee6-981b-ad321a20c0a3
-- title:
--   TRGap: gc support phys
-- statement:
--   The TRGap construction uses the gc support phys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemHighestWeightSubIff.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemHighestWeightSubIff.lean#L22-L33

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.gc_support_phys {ε : Fin n → Bool} {f : Fock n} (hf : f ∈ physFock ε) {s : Finset (Fin (n * n))}
    (hs : (fockBasis n).coord s f ≠ 0) : s ⊆ lfPhysModes ε := by sorry
