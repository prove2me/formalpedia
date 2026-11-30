-- Prove2me | Theorems.hex_b7.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Targets_addSubgroup_fg_map_5069a9fc7eeb
-- name    : P2M_GroundTheory_Heights__Heights_Targets_addSubgroup_fg_map_5069a9fc7eeb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:39.917363+00:00
-- url     : https://prove2.me/theorems/b700cd76-2032-569c-9cd8-09cdaf0582bd
-- title:
--   P2 M Ground Theory Heights  Heights Targets add Subgroup fg map 5069a9fc7eeb: P2 M Ground Theory Heights  Heights Targets add Subgroup fg map 5069a9fc7eeb
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets add Subgroup fg map 5069a9fc7eeb construction uses the P2 M Ground Theory Heights  Heights Targets add Subgroup fg map 5069a9fc7eeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveBoxLattice.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveBoxLattice.lean#L52-L56

import Mathlib
import Definitions.hex_a1.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxLattice
import Definitions.hex_9c.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveFieldNumber
import Definitions.hex_87.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveEmbedOrbit
import Definitions.hex_95.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartLatFull
import Definitions.hex_8c.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNumberFieldBoxCount
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_99.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveBoxLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.Inter

theorem P2M_GroundTheory_Heights__Heights_Targets_addSubgroup_fg_map_5069a9fc7eeb {G H : Type*} [AddCommGroup G] [AddCommGroup H] {A : AddSubgroup G} (hA : A.FG)
    (f : G →+ H) : (A.map f).FG := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«addSubgroup_fg_map» := P2M_GroundTheory_Heights__Heights_Targets_addSubgroup_fg_map_5069a9fc7eeb
