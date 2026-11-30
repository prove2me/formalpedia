-- Prove2me | Theorems.hex_c5.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_relIndex_stacked_ad0aef5506b1
-- name    : P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_relIndex_stacked_ad0aef5506b1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:51:32.247269+00:00
-- url     : https://prove2.me/theorems/c54b59dc-182b-4638-9b01-2680427837af
-- title:
--   P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt rel Index stacked ad0aef5506b1: P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt rel Index stacked ad0aef5506b1
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt rel Index stacked ad0aef5506b1 construction uses the P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt rel Index stacked ad0aef5506b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedDegree.lean#L56-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedDegree.lean#L56-L75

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

theorem P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_relIndex_stacked_ad0aef5506b1 {T : Type} [Fintype T] [DecidableEq T] {F F' : HermLattice K i}
    (h : F'.lattice ≤ F.lattice) (b : Module.Basis T ℤ (dualLattice F))
    (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ)
    (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) :
    ((dualLattice F).toAddSubgroup.relIndex (dualLattice F').toAddSubgroup : ℝ) = ∏ t, |(a t : ℝ)| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualStackedDegreeAlt».«relIndex_stacked» := P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_relIndex_stacked_ad0aef5506b1
