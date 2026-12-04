-- Prove2me | Theorems.hex_d5.hex_da.Thm_P2M_GroundTheory_Heights__Theta_mixedMulVecEquiv_apply_2e56e7f89b5a
-- name    : P2M_GroundTheory_Heights__Theta_mixedMulVecEquiv_apply_2e56e7f89b5a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:31.664456+00:00
-- url     : https://prove2.me/theorems/d5dad080-6253-5141-9d9b-61c8532bb274
-- title:
--   P2 M Ground Theory Heights  Theta mixed Mul Vec Equiv apply 2e56e7f89b5a: P2 M Ground Theory Heights  Theta mixed Mul Vec Equiv apply 2e56e7f89b5a
-- statement:
--   The P2 M Ground Theory Heights  Theta mixed Mul Vec Equiv apply 2e56e7f89b5a construction uses the P2 M Ground Theory Heights  Theta mixed Mul Vec Equiv apply 2e56e7f89b5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L97-L98

import Mathlib
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Measure Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
noncomputable section
set_option synthInstance.maxSize 1000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]
variable (M : Matrix κ ι K) (N : Matrix ι κ K)

theorem P2M_GroundTheory_Heights__Theta_mixedMulVecEquiv_apply_2e56e7f89b5a (hNM : N * M = 1) (hMN : M * N = 1) (u : ι → mixedSpace K) :
    mixedMulVecEquiv M N hNM hMN u = M.map (mixedEmbedding K) *ᵥ u := by sorry

alias «GroundTheory».«Heights₂».«Theta».«mixedMulVecEquiv_apply» := P2M_GroundTheory_Heights__Theta_mixedMulVecEquiv_apply_2e56e7f89b5a
