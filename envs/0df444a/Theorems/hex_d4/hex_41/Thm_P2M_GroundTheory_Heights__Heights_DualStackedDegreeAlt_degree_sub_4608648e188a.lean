-- Prove2me | Theorems.hex_d4.hex_41.Thm_P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_degree_sub_4608648e188a
-- name    : P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_degree_sub_4608648e188a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:42:24.141936+00:00
-- url     : https://prove2.me/theorems/d44178c0-d3d2-4003-9f87-f413b828fa27
-- title:
--   P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt degree sub 4608648e188a: P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt degree sub 4608648e188a
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt degree sub 4608648e188a construction uses the P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt degree sub 4608648e188a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedDegree.lean#L39-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedDegree.lean#L39-L54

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

theorem P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_degree_sub_4608648e188a (F F' : HermLattice K i) (h : F'.lattice ≤ F.lattice) :
    F.withStdMetric.degree - F'.withStdMetric.degree =
      Real.log (F'.lattice.toAddSubgroup.relIndex F.lattice.toAddSubgroup) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualStackedDegreeAlt».«degree_sub» := P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_degree_sub_4608648e188a
