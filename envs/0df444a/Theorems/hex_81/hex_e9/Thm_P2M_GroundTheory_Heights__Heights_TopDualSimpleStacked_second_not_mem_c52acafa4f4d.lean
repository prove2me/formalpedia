-- Prove2me | Theorems.hex_81.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_second_not_mem_c52acafa4f4d
-- name    : P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_second_not_mem_c52acafa4f4d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:49:06.960783+00:00
-- url     : https://prove2.me/theorems/81e9be05-9795-5e5a-b903-767f8351975e
-- title:
--   P2 M Ground Theory Heights  Heights Top Dual Simple Stacked second not mem c52acafa4f4d: P2 M Ground Theory Heights  Heights Top Dual Simple Stacked second not mem c52acafa4f4d
-- statement:
--   The P2 M Ground Theory Heights  Heights Top Dual Simple Stacked second not mem c52acafa4f4d construction uses the P2 M Ground Theory Heights  Heights Top Dual Simple Stacked second not mem c52acafa4f4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopSimpleStacked.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopSimpleStacked.lean#L49-L57

import Mathlib
import Definitions.hex_69.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleStacked
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_0a.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassFibreDegree
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_59.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLineSemipositive
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_f4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassArithVar
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualSimpleStacked
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_second_not_mem_c52acafa4f4d {P : Ideal (MRing (dualBlocks T))} (hP : P.IsPrime) (a : T → ℤ) {t : T}
    (h : (C (a t) * X ⟨(), t⟩ : MRing (dualBlocks T)) ∉ P) :
    graphSecond t ∉ graphIdeal P (linForm (stackedDiag a)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TopDualSimpleStacked».«second_not_mem» := P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_second_not_mem_c52acafa4f4d
