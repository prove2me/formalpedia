-- Prove2me | Theorems.hex_79.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_smul_mem_dual_of_mem_ann_a09999e6b78a
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_smul_mem_dual_of_mem_ann_a09999e6b78a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:41:49.724962+00:00
-- url     : https://prove2.me/theorems/79a2a6e2-950b-56dc-a680-82f823987039
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates smul mem dual of mem ann a09999e6b78a: P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates smul mem dual of mem ann
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates smul mem dual of mem ann a09999e6b78a construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates smul mem dual of mem ann a09999e6b78a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L44-L50

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords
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
open NumberField Matrix StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {F F' : HermLattice K i}

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_smul_mem_dual_of_mem_ann_a09999e6b78a (hle : F'.lattice ≤ F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {y : Fin i → K} (hyF : y ∈ F.lattice) (hy : y ∉ F'.lattice) {c : 𝓞 K} (hc : c ∈ ann F'.lattice y)
    {φ : Fin i → K} (hφ : φ ∈ dualLattice F') : algebraMap (𝓞 K) K c • φ ∈ dualLattice F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCoordinates».«smul_mem_dual_of_mem_ann» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_smul_mem_dual_of_mem_ann_a09999e6b78a
