-- Prove2me | Theorems.hex_da.hex_e2.Thm_P2M_GroundTheory_Heights__Theta_adelicFourierPi_comp_mulVec_f646b4955eb7
-- name    : P2M_GroundTheory_Heights__Theta_adelicFourierPi_comp_mulVec_f646b4955eb7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:17:18.822269+00:00
-- url     : https://prove2.me/theorems/dae25368-5bbd-5368-bda0-3fd5ea8ae57b
-- title:
--   P2 M Ground Theory Heights  Theta adelic Fourier Pi comp mul Vec f646b4955eb7: P2 M Ground Theory Heights  Theta adelic Fourier Pi comp mul Vec f646b4955eb7
-- statement:
--   The P2 M Ground Theory Heights  Theta adelic Fourier Pi comp mul Vec f646b4955eb7 construction uses the P2 M Ground Theory Heights  Theta adelic Fourier Pi comp mul Vec f646b4955eb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L212-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L212-L230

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
omit [Fintype κ] [DecidableEq κ]

theorem P2M_GroundTheory_Heights__Theta_adelicFourierPi_comp_mulVec_f646b4955eb7 (M N : Matrix ι ι K) (hNM : N * M = 1) (hMN : M * N = 1)
    (F : (ι → 𝔸[K]) → ℂ) (y : ι → 𝔸[K]) :
    adelicFourierPi K (fun x ↦ F (M.map (algebraMap K 𝔸[K]) *ᵥ x)) y =
      adelicFourierPi K F ((N.map (algebraMap K 𝔸[K]))ᵀ *ᵥ y) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«adelicFourierPi_comp_mulVec» := P2M_GroundTheory_Heights__Theta_adelicFourierPi_comp_mulVec_f646b4955eb7
