-- Prove2me | Theorems.hex_8f.hex_fd.Thm_P2M_GroundTheory_Heights__Theta_adeleInfHom_algebraMap_f414cd9a59a1
-- name    : P2M_GroundTheory_Heights__Theta_adeleInfHom_algebraMap_f414cd9a59a1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:54.658197+00:00
-- url     : https://prove2.me/theorems/8ffd4419-be6e-54fe-b983-21f08c024d9d
-- title:
--   P2 M Ground Theory Heights  Theta adele Inf Hom algebra Map f414cd9a59a1: P2 M Ground Theory Heights  Theta adele Inf Hom algebra Map f414cd9a59a1
-- statement:
--   The P2 M Ground Theory Heights  Theta adele Inf Hom algebra Map f414cd9a59a1 construction uses the P2 M Ground Theory Heights  Theta adele Inf Hom algebra Map f414cd9a59a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L48-L51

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

theorem P2M_GroundTheory_Heights__Theta_adeleInfHom_algebraMap_f414cd9a59a1 (k : K) :
    adeleInfHom (algebraMap K 𝔸[K] k) = mixedEmbedding K k := by sorry

alias «GroundTheory».«Heights₂».«Theta».«adeleInfHom_algebraMap» := P2M_GroundTheory_Heights__Theta_adeleInfHom_algebraMap_f414cd9a59a1
