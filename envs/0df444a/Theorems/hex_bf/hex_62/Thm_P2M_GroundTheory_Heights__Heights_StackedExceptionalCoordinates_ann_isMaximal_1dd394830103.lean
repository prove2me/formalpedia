-- Prove2me | Theorems.hex_bf.hex_62.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_ann_isMaximal_1dd394830103
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_ann_isMaximal_1dd394830103
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:44:24.113129+00:00
-- url     : https://prove2.me/theorems/bf62d510-ab73-59e5-b906-3c1c83e11f2c
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates ann is Maximal 1dd394830103: P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates ann is Maximal 1dd394830103
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates ann is Maximal 1dd394830103 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates ann is Maximal 1dd394830103 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L32-L42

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_ann_isMaximal_1dd394830103 (hle : F'.lattice ≤ F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {y : Fin i → K} (hyF : y ∈ F.lattice) (hy : y ∉ F'.lattice) : (ann F'.lattice y).IsMaximal := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCoordinates».«ann_isMaximal» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_ann_isMaximal_1dd394830103
