-- Prove2me | Theorems.hex_cc.hex_0d.Thm_P2M_GroundTheory_Heights__Theta_measurePreserving_comp_equiv_7e3432c41f16
-- name    : P2M_GroundTheory_Heights__Theta_measurePreserving_comp_equiv_7e3432c41f16
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:21:47.327867+00:00
-- url     : https://prove2.me/theorems/cc0dfae4-83a2-55cb-906c-b4bab7834f4d
-- title:
--   P2 M Ground Theory Heights  Theta measure Preserving comp equiv 7e3432c41f16: P2 M Ground Theory Heights  Theta measure Preserving comp equiv 7e3432c41f16
-- statement:
--   The P2 M Ground Theory Heights  Theta measure Preserving comp equiv 7e3432c41f16 construction uses the P2 M Ground Theory Heights  Theta measure Preserving comp equiv 7e3432c41f16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L19-L33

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

theorem P2M_GroundTheory_Heights__Theta_measurePreserving_comp_equiv_7e3432c41f16 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (e : κ ≃ ι) :
    MeasurePreserving (fun x : ι → α ↦ x ∘ e) (Measure.pi fun _ ↦ μ)
      (Measure.pi fun _ ↦ μ) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«measurePreserving_comp_equiv» := P2M_GroundTheory_Heights__Theta_measurePreserving_comp_equiv_7e3432c41f16
