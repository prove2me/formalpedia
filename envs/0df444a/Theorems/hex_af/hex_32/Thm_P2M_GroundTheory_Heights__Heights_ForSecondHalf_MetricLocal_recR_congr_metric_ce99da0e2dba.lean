-- Prove2me | Theorems.hex_af.hex_32.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_recR_congr_metric_ce99da0e2dba
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_recR_congr_metric_ce99da0e2dba
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:42:34.151748+00:00
-- url     : https://prove2.me/theorems/af321a58-7b2e-4e34-9a49-f26e0ec240e1
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Metric Local rec R congr metric ce99da0e2dba: P2 M Ground Theory Heights  Heights For Second Half Metric Local rec R congr metric ce99da0e2dba
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Metric Local rec R congr metric ce99da0e2dba construction uses the P2 M Ground Theory Heights  Heights For Second Half Metric Local rec R congr metric ce99da0e2dba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/MetricLocal.lean#L27-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/MetricLocal.lean#L27-L44

import Mathlib
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ff.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterExtLocal
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open GroundTheory.Heights₂.Heights.ForSecondHalf.MetricLocal
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_recR_congr_metric_ce99da0e2dba (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ)
    (P : Ideal (MRing ι)) {m : ℕ} (L L' : Fin m → HermLine ι) (C C' : HermLine ι) (s : MRing ι)
    (hI : ∀ W ∈ divSupp P s, IsHorizontal W → I W m L = I W m L')
    (ha : ∀ j, (L j).a = (L' j).a) (hh : ∀ j, ∀ z ∈ mcPts P, (L j).h z = (L' j).h z)
    (hC : ∀ z ∈ mcPts P, C.h z = C'.h z) :
    recR I P L C s = recR I P L' C' s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«MetricLocal».«recR_congr_metric» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_recR_congr_metric_ce99da0e2dba
