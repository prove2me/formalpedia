-- Prove2me | Theorems.hex_d0.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGraphDeg_ratio_mem_f2b76f875bf8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGraphDeg_ratio_mem_f2b76f875bf8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:27:18.148161+00:00
-- url     : https://prove2.me/theorems/d01a80fa-5c07-56b7-bede-07972353f622
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Graph Deg ratio mem f2b76f875bf8: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Graph Deg ratio mem f2b76f875bf8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Graph Deg ratio mem f2b76f875bf8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Graph Deg ratio mem f2b76f875bf8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGraphDeg.lean#L78-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGraphDeg.lean#L78-L95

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGraphDeg_ratio_mem_f2b76f875bf8 {D : ℕ} (G : GenFibre (inrV (ι := GlobalTheory (Fin (D + 1))) (ι₂ := GlobalTheory (Veronese.Idx D))) (Γ D))
    (i : Fin (D + 1)) : G.x' (xc i) / G.x' (xc 0) ∈ (⊥ : IntermediateField G.Φ G.Φ') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGraphDeg».«ratio_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGraphDeg_ratio_mem_f2b76f875bf8
