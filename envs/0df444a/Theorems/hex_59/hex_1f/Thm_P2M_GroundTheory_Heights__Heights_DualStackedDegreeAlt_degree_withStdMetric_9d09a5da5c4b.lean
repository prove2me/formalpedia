-- Prove2me | Theorems.hex_59.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_degree_withStdMetric_9d09a5da5c4b
-- name    : P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_degree_withStdMetric_9d09a5da5c4b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:41:25.722572+00:00
-- url     : https://prove2.me/theorems/591f6504-f67c-5086-b420-62423b7ce9dd
-- title:
--   P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt degree with Std Metric 9d09a5da5c4b: P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt degree with Std Metric 9d09a5da5c4b
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt degree with Std Metric 9d09a5da5c4b construction uses the P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt degree with Std Metric 9d09a5da5c4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedDegree.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedDegree.lean#L24-L37

import Mathlib
import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedDegree
import Definitions.hex_40.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeIndex
import Definitions.hex_e9.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopLatticeChange
import Definitions.hex_c9.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesGenIndexTrans
import Definitions.hex_ef.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesGenIndexDet
import Definitions.hex_31.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesLatticeBasis
import Definitions.hex_c3.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesIsLattice
import Definitions.hex_59.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedDegree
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
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualStackedDegreeAlt
variable {K : Type} [Field K] [NumberField K] {i : ℕ}

theorem P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_degree_withStdMetric_9d09a5da5c4b (F : HermLattice K i) :
    F.withStdMetric.degree = Real.log (genIndex F.lattice.toAddSubgroup
      (HermLattice.standard K i).lattice.toAddSubgroup) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualStackedDegreeAlt».«degree_withStdMetric» := P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_degree_withStdMetric_9d09a5da5c4b
