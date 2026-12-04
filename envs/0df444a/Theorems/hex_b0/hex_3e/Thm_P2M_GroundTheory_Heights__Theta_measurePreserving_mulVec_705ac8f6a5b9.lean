-- Prove2me | Theorems.hex_b0.hex_3e.Thm_P2M_GroundTheory_Heights__Theta_measurePreserving_mulVec_705ac8f6a5b9
-- name    : P2M_GroundTheory_Heights__Theta_measurePreserving_mulVec_705ac8f6a5b9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:17:19.550673+00:00
-- url     : https://prove2.me/theorems/b03ec3f6-8e67-57b6-8e12-e227c44efdac
-- title:
--   P2 M Ground Theory Heights  Theta measure Preserving mul Vec 705ac8f6a5b9: P2 M Ground Theory Heights  Theta measure Preserving mul Vec 705ac8f6a5b9
-- statement:
--   The P2 M Ground Theory Heights  Theta measure Preserving mul Vec 705ac8f6a5b9 construction uses the P2 M Ground Theory Heights  Theta measure Preserving mul Vec 705ac8f6a5b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L172-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L172-L208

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

theorem P2M_GroundTheory_Heights__Theta_measurePreserving_mulVec_705ac8f6a5b9 (hNM : N * M = 1) (hMN : M * N = 1) :
    MeasurePreserving (fun x : ι → 𝔸[K] ↦ M.map (algebraMap K 𝔸[K]) *ᵥ x)
      (adeleMeasurePi K) (adeleMeasurePi K) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«measurePreserving_mulVec» := P2M_GroundTheory_Heights__Theta_measurePreserving_mulVec_705ac8f6a5b9
