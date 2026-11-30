-- Prove2me | Theorems.hex_4a.hex_96.Thm_P2M_GroundTheory_Heights__Theta_continuous_char_comp_b200d50f3320
-- name    : P2M_GroundTheory_Heights__Theta_continuous_char_comp_b200d50f3320
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:39:00.274614+00:00
-- url     : https://prove2.me/theorems/4a96eb8c-46b5-40c2-8dcd-68941043a171
-- title:
--   P2 M Ground Theory Heights  Theta continuous char comp b200d50f3320: P2 M Ground Theory Heights  Theta continuous char comp b200d50f3320
-- statement:
--   The P2 M Ground Theory Heights  Theta continuous char comp b200d50f3320 construction uses the P2 M Ground Theory Heights  Theta continuous char comp b200d50f3320 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilBox.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilBox.lean#L63-L65

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_94.hex_f8.Def_GroundTheory_HeightsAndTheta_Theta_WeilBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.LocalField ValuativeRel MeasureTheory Measure Topology Filter Matrix
open scoped WithZero NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι]
variable [MeasurableSpace F] [BorelSpace F]
variable {ψ : AddChar F Circle}
variable (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ

theorem P2M_GroundTheory_Heights__Theta_continuous_char_comp_b200d50f3320 {g : (ι → F) → F} (hg : Continuous g) :
    Continuous fun x => (ψ (g x) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«continuous_char_comp» := P2M_GroundTheory_Heights__Theta_continuous_char_comp_b200d50f3320
