-- Prove2me | Theorems.hex_bf.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGraphDeg_isMultiHomog_forms_c1e6f2decba1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGraphDeg_isMultiHomog_forms_c1e6f2decba1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:27:18.285679+00:00
-- url     : https://prove2.me/theorems/bf5dd6aa-46fb-5073-99a5-db1a36217ccf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Graph Deg is Multi Homog forms c1e6f2decba1: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Graph Deg is Multi Homog forms c1e6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Graph Deg is Multi Homog forms c1e6f2decba1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Graph Deg is Multi Homog forms c1e6f2decba1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGraphDeg.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGraphDeg.lean#L20-L30

import Mathlib
import Definitions.hex_fe.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseGraph
import Definitions.hex_9d.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseArith
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_00.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_QuotientMapImageZInjective
import Definitions.hex_71.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartRankAdjoin
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_63.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGraphDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGraphDeg

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGraphDeg_isMultiHomog_forms_c1e6f2decba1 (D : ℕ) (q : Ix (Veronese.Idx D)) :
    IsMultiHomog (Veronese.forms D q) ((fun _ _ => 2 : Unit → Unit → ℕ) q.1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGraphDeg».«isMultiHomog_forms» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGraphDeg_isMultiHomog_forms_c1e6f2decba1
