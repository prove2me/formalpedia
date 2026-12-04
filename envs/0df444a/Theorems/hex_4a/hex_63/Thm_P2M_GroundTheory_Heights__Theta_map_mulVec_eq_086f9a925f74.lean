-- Prove2me | Theorems.hex_4a.hex_63.Thm_P2M_GroundTheory_Heights__Theta_map_mulVec_eq_086f9a925f74
-- name    : P2M_GroundTheory_Heights__Theta_map_mulVec_eq_086f9a925f74
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T14:21:22.363389+00:00
-- url     : https://prove2.me/theorems/4a63bebc-a2bd-571b-ac5d-4d7cede64ff0
-- title:
--   P2 M Ground Theory Heights  Theta map mul Vec eq 086f9a925f74: P2 M Ground Theory Heights  Theta map mul Vec eq 086f9a925f74
-- statement:
--   The P2 M Ground Theory Heights  Theta map mul Vec eq 086f9a925f74 construction uses the P2 M Ground Theory Heights  Theta map mul Vec eq 086f9a925f74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L60-L62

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

theorem P2M_GroundTheory_Heights__Theta_map_mulVec_eq_086f9a925f74 {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (M : Matrix κ ι R)
    (x : ι → R) : (fun k ↦ h ((M *ᵥ x) k)) = M.map h *ᵥ fun i ↦ h (x i) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«map_mulVec_eq» := P2M_GroundTheory_Heights__Theta_map_mulVec_eq_086f9a925f74
