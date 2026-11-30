-- Prove2me | Theorems.hex_5e.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_UpperTriangularMatrices_volume_triCo_isAddHaar
-- name    : ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices.volume_triCo_isAddHaar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:36:28.21113+00:00
-- url     : https://prove2.me/theorems/5e53579b-67f9-5a0f-a45f-d9a6babc6b4d
-- title:
--   Upper Triangular Matrices: volume tri Co is Add Haar
-- statement:
--   The Upper Triangular Matrices construction uses the volume tri Co is Add Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriHaarA.lean#L193-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriHaarA.lean#L193-L196

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_28.hex_05.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaarA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices.volume_triCo_isAddHaar : (volume : Measure (TriCo N)).IsAddHaarMeasure := by sorry
