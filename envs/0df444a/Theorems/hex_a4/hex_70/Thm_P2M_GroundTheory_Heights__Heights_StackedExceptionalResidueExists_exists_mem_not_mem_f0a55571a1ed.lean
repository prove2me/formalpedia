-- Prove2me | Theorems.hex_a4.hex_70.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalResidueExists_exists_mem_not_mem_f0a55571a1ed
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalResidueExists_exists_mem_not_mem_f0a55571a1ed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:37:12.023995+00:00
-- url     : https://prove2.me/theorems/a4700f75-9f91-43db-b349-cabe586ba87f
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Residue Exists exists mem not mem f0a55571a1ed: P2 M Ground Theory Heights  Heights Stacked Exceptional Residue Exists exists mem not mem f0a555
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Residue Exists exists mem not mem f0a55571a1ed construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Residue Exists exists mem not mem f0a55571a1ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcResidueExists.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcResidueExists.lean#L18-L25

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_d7.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeModPrime
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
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
open NumberField StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalResidueExists
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i}

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalResidueExists_exists_mem_not_mem_f0a55571a1ed (hlt : F'.lattice < F.lattice) :
    ∃ φc ∈ dualLattice F', φc ∉ dualLattice F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalResidueExists».«exists_mem_not_mem» := P2M_GroundTheory_Heights__Heights_StackedExceptionalResidueExists_exists_mem_not_mem_f0a55571a1ed
