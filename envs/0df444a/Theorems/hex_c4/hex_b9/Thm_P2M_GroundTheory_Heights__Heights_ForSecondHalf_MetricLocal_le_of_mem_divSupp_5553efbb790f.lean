-- Prove2me | Theorems.hex_c4.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_le_of_mem_divSupp_5553efbb790f
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_le_of_mem_divSupp_5553efbb790f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:42:24.528134+00:00
-- url     : https://prove2.me/theorems/c4b94ebc-b8ec-549d-8bea-9c58666dbdc7
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Metric Local le of mem div Supp 5553efbb790f: P2 M Ground Theory Heights  Heights For Second Half Metric Local le of mem div Supp 5553efbb790f
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Metric Local le of mem div Supp 5553efbb790f construction uses the P2 M Ground Theory Heights  Heights For Second Half Metric Local le of mem div Supp 5553efbb790f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/MetricLocal.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/MetricLocal.lean#L19-L20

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
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_le_of_mem_divSupp_5553efbb790f {P W : Ideal (MRing ι)} {s : MRing ι} (hW : W ∈ divSupp P s) : P ≤ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«MetricLocal».«le_of_mem_divSupp» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_le_of_mem_divSupp_5553efbb790f
