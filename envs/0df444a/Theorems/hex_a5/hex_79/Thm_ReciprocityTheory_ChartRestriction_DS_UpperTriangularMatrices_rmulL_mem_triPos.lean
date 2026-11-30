-- Prove2me | Theorems.hex_a5.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_UpperTriangularMatrices_rmulL_mem_triPos
-- name    : ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices.rmulL_mem_triPos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:56:11.852625+00:00
-- url     : https://prove2.me/theorems/a579bd36-899a-5e0f-bdcf-a96fb7747ff5
-- title:
--   Upper Triangular Matrices: rmul L mem tri Pos
-- statement:
--   The Upper Triangular Matrices construction uses the rmul L mem tri Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriHaarA.lean#L220-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriHaarA.lean#L220-L223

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

theorem ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices.rmulL_mem_triPos (t0 t : TriCo N) (h0 : t0 ∈ triPos N) :
    rmulL (upMat t0) t ∈ triPos N ↔ t ∈ triPos N := by sorry
