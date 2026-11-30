-- Prove2me | Theorems.hex_7a.hex_6a.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_UpperTriangularMatrices_upMat_triCoOf_mul__12d794e6dc1a
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_UpperTriangularMatrices_upMat_triCoOf_mul__12d794e6dc1a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:20:53.302077+00:00
-- url     : https://prove2.me/theorems/7a6a5683-b0d2-5085-a6d3-60d954e0bb97
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Upper Triangular Matrices up Mat tri Co Of mul  12d794e6dc1a: P2 M Reciprocity Theory Chart Restriction DS Upper Triangular Matrices up Mat tri Co Of mul
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Upper Triangular Matrices up Mat tri Co Of mul  12d794e6dc1a construction uses the P2 M Reciprocity Theory Chart Restriction DS Upper Triangular Matrices up Mat tri Co Of mul  12d794e6dc1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriHaarA.lean#L184-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriHaarA.lean#L184-L191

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_UpperTriangularMatrices_upMat_triCoOf_mul__12d794e6dc1a (t t0 : TriCo N) :
    upMat (triCoOf (upMat t * upMat t0)) = upMat t * upMat t0 ∧
      ∀ j, (triCoOf (upMat t * upMat t0)).1 j = t.1 j * t0.1 j := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«UpperTriangularMatrices».«upMat_triCoOf_mul'» := P2M_ReciprocityTheory_ChartRestriction_DS_UpperTriangularMatrices_upMat_triCoOf_mul__12d794e6dc1a
