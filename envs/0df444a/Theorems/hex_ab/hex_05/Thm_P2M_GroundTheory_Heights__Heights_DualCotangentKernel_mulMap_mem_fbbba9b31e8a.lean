-- Prove2me | Theorems.hex_ab.hex_05.Thm_P2M_GroundTheory_Heights__Heights_DualCotangentKernel_mulMap_mem_fbbba9b31e8a
-- name    : P2M_GroundTheory_Heights__Heights_DualCotangentKernel_mulMap_mem_fbbba9b31e8a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:44:50.455215+00:00
-- url     : https://prove2.me/theorems/ab0550f1-b3d3-59c9-b834-35174dbbbaba
-- title:
--   P2 M Ground Theory Heights  Heights Dual Cotangent Kernel mul Map mem fbbba9b31e8a: P2 M Ground Theory Heights  Heights Dual Cotangent Kernel mul Map mem fbbba9b31e8a
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Cotangent Kernel mul Map mem fbbba9b31e8a construction uses the P2 M Ground Theory Heights  Heights Dual Cotangent Kernel mul Map mem fbbba9b31e8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualCotangentKer.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualCotangentKer.lean#L35-L44

import Mathlib
import Definitions.hex_70.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualCotangentKer
import Definitions.hex_ea.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualCotangentKer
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
open NumberField Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.DualCotangentKernel
variable {K : Type} [Field K] [NumberField K] {i : ℕ}

theorem P2M_GroundTheory_Heights__Heights_DualCotangentKernel_mulMap_mem_fbbba9b31e8a (F : HermLattice K i) {k : Type} [Field k] (ρ : 𝓞 K →+* k) (c : 𝓞 K)
    {χ : dualLattice F} (hχ : χ ∈ Submodule.span ℤ (prodSet F ρ)) :
    mulMap F c χ ∈ Submodule.span ℤ (prodSet F ρ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualCotangentKernel».«mulMap_mem» := P2M_GroundTheory_Heights__Heights_DualCotangentKernel_mulMap_mem_fbbba9b31e8a
