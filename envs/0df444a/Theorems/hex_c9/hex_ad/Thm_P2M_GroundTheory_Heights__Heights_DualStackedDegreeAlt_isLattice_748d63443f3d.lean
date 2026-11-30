-- Prove2me | Theorems.hex_c9.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_isLattice_748d63443f3d
-- name    : P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_isLattice_748d63443f3d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:40.691353+00:00
-- url     : https://prove2.me/theorems/c9ad7532-2fb8-491b-927e-64d94a8b00c7
-- title:
--   P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt is Lattice 748d63443f3d: P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt is Lattice 748d63443f3d
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt is Lattice 748d63443f3d construction uses the P2 M Ground Theory Heights  Heights Dual Stacked Degree Alt is Lattice 748d63443f3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedDegree.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedDegree.lean#L21-L22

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

theorem P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_isLattice_748d63443f3d (F : HermLattice K i) : Submodule.IsLattice ℚ (F.lattice.restrictScalars ℤ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualStackedDegreeAlt».«isLattice» := P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_isLattice_748d63443f3d
