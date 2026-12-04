-- Prove2me | Theorems.hex_72.hex_e5.Thm_P2M_GroundTheory_Heights__Theta_infPartPi_eq_adeleInfHom_33d292c0846f
-- name    : P2M_GroundTheory_Heights__Theta_infPartPi_eq_adeleInfHom_33d292c0846f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T14:21:08.818095+00:00
-- url     : https://prove2.me/theorems/72e522c4-0a59-528b-be7f-7b16a05b518f
-- title:
--   P2 M Ground Theory Heights  Theta inf Part Pi eq adele Inf Hom 33d292c0846f: P2 M Ground Theory Heights  Theta inf Part Pi eq adele Inf Hom 33d292c0846f
-- statement:
--   The P2 M Ground Theory Heights  Theta inf Part Pi eq adele Inf Hom 33d292c0846f construction uses the P2 M Ground Theory Heights  Theta inf Part Pi eq adele Inf Hom 33d292c0846f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L43-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L43-L43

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
omit [Fintype ι]

theorem P2M_GroundTheory_Heights__Theta_infPartPi_eq_adeleInfHom_33d292c0846f (x : ι → 𝔸[K]) : infPartPi x = fun i ↦ adeleInfHom (x i) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«infPartPi_eq_adeleInfHom» := P2M_GroundTheory_Heights__Theta_infPartPi_eq_adeleInfHom_33d292c0846f
