-- Prove2me | Theorems.hex_8e.hex_e6.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_uh_mul__9048a051b264
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_uh_mul__9048a051b264
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:34:18.927955+00:00
-- url     : https://prove2.me/theorems/8ee6e5dd-d2ed-509e-9a0b-d8ed36453736
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Curve Continuity uh mul  9048a051b264: P2 M Reciprocity Theory Chart Restriction DS Lap Curve Continuity uh mul  9048a051b264
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Curve Continuity uh mul  9048a051b264 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Curve Continuity uh mul  9048a051b264 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/ContinuousSecondMatrix.lean#L151-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/ContinuousSecondMatrix.lean#L151-L158

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_57.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntSOfSIntFin
import Definitions.hex_91.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_InHolds
import Definitions.hex_b2.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_JSIntFin
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_93.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_ContinuousSecondMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_uh_mul__9048a051b264 {k r : ℕ} {a b : Mat k r} (ha : a ∈ UH (Hpk k r)) (hb : b ∈ UH (Hpk k r)) :
    a * b ∈ UH (Hpk k r) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«CurveContinuity».«uh_mul'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_uh_mul__9048a051b264
