-- Prove2me | Theorems.hex_5b.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_gmMeas_compact_lt_top
-- name    : ReciprocityTheory.ChartRestriction.DS.gmMeas_compact_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:57:14.805244+00:00
-- url     : https://prove2.me/theorems/5bad751f-bfd9-5e48-903a-1881e0afb380
-- title:
--   DS: gm Meas compact lt top
-- statement:
--   The DS construction uses the gm Meas compact lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/LeftMulMapEqTransposeConj.lean#L155-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/LeftMulMapEqTransposeConj.lean#L155-L169

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_35.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_LeftMulMapEqTransposeConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.gmMeas_compact_lt_top (K : Set (Fin N → Fin N → ℂ)) (hK : IsCompact K)
    (hK0 : ∀ Z ∈ K, (Matrix.of Z).det ≠ 0) : gmMeas N K < ⊤ := by sorry
