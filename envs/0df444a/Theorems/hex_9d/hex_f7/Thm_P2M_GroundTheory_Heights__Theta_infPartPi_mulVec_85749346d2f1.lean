-- Prove2me | Theorems.hex_9d.hex_f7.Thm_P2M_GroundTheory_Heights__Theta_infPartPi_mulVec_85749346d2f1
-- name    : P2M_GroundTheory_Heights__Theta_infPartPi_mulVec_85749346d2f1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:30.191748+00:00
-- url     : https://prove2.me/theorems/9df74a8e-9024-507a-98f9-1a3f8c3041ec
-- title:
--   P2 M Ground Theory Heights  Theta inf Part Pi mul Vec 85749346d2f1: P2 M Ground Theory Heights  Theta inf Part Pi mul Vec 85749346d2f1
-- statement:
--   The P2 M Ground Theory Heights  Theta inf Part Pi mul Vec 85749346d2f1 construction uses the P2 M Ground Theory Heights  Theta inf Part Pi mul Vec 85749346d2f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L100-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L100-L106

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

theorem P2M_GroundTheory_Heights__Theta_infPartPi_mulVec_85749346d2f1 (hNM : N * M = 1) (hMN : M * N = 1) (x : ι → 𝔸[K]) :
    infPartPi (M.map (algebraMap K 𝔸[K]) *ᵥ x) =
      mixedMulVecEquiv M N hNM hMN (infPartPi x) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«infPartPi_mulVec» := P2M_GroundTheory_Heights__Theta_infPartPi_mulVec_85749346d2f1
