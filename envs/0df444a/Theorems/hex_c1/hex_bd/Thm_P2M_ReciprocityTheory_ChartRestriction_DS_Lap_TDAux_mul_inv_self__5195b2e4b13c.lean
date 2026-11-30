-- Prove2me | Theorems.hex_c1.hex_bd.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_mul_inv_self__5195b2e4b13c
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_mul_inv_self__5195b2e4b13c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:33:48.899687+00:00
-- url     : https://prove2.me/theorems/c1bd674c-43d3-5c98-a558-6ccdfacc04a3
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap TDAux mul inv self  5195b2e4b13c: P2 M Reciprocity Theory Chart Restriction DS Lap TDAux mul inv self  5195b2e4b13c
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap TDAux mul inv self  5195b2e4b13c construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap TDAux mul inv self  5195b2e4b13c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/CoefXHasDeriv.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/CoefXHasDeriv.lean#L21-L22

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_mul_inv_self__5195b2e4b13c {x : Mat k r} (hx : Formalism.REAL.inUJ ε x) : x * x⁻¹ = 1 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«TDAux».«mul_inv_self'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_mul_inv_self__5195b2e4b13c
