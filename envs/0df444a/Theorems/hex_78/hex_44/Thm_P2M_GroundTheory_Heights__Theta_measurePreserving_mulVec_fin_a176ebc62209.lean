-- Prove2me | Theorems.hex_78.hex_44.Thm_P2M_GroundTheory_Heights__Theta_measurePreserving_mulVec_fin_a176ebc62209
-- name    : P2M_GroundTheory_Heights__Theta_measurePreserving_mulVec_fin_a176ebc62209
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:29.525243+00:00
-- url     : https://prove2.me/theorems/7844d53c-23ff-5e1c-b694-1a311a94e644
-- title:
--   P2 M Ground Theory Heights  Theta measure Preserving mul Vec fin a176ebc62209: P2 M Ground Theory Heights  Theta measure Preserving mul Vec fin a176ebc62209
-- statement:
--   The P2 M Ground Theory Heights  Theta measure Preserving mul Vec fin a176ebc62209 construction uses the P2 M Ground Theory Heights  Theta measure Preserving mul Vec fin a176ebc62209 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L141-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L141-L170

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
omit [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem P2M_GroundTheory_Heights__Theta_measurePreserving_mulVec_fin_a176ebc62209 {n : ℕ} (M N : Matrix (Fin n) (Fin n) K) (hNM : N * M = 1)
    (hMN : M * N = 1) :
    MeasurePreserving (fun x : Fin n → 𝔸[K] ↦ M.map (algebraMap K 𝔸[K]) *ᵥ x)
      (adeleMeasurePi K) (adeleMeasurePi K) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«measurePreserving_mulVec_fin» := P2M_GroundTheory_Heights__Theta_measurePreserving_mulVec_fin_a176ebc62209
