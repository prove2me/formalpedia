-- Prove2me | Theorems.hex_cf.hex_e5.Thm_P2M_GroundTheory_Heights__Theta_continuous_dotProduct_right_f95f169b379b
-- name    : P2M_GroundTheory_Heights__Theta_continuous_dotProduct_right_f95f169b379b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:40:21.880166+00:00
-- url     : https://prove2.me/theorems/cfe55d30-40cb-4501-bb89-5a08e0775bc6
-- title:
--   P2 M Ground Theory Heights  Theta continuous dot Product right f95f169b379b: P2 M Ground Theory Heights  Theta continuous dot Product right f95f169b379b
-- statement:
--   The P2 M Ground Theory Heights  Theta continuous dot Product right f95f169b379b construction uses the P2 M Ground Theory Heights  Theta continuous dot Product right f95f169b379b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilBox.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilBox.lean#L57-L58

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

theorem P2M_GroundTheory_Heights__Theta_continuous_dotProduct_right_f95f169b379b (y : ι → F) : Continuous fun x : ι → F => x ⬝ᵥ y := by sorry

alias «GroundTheory».«Heights₂».«Theta».«continuous_dotProduct_right» := P2M_GroundTheory_Heights__Theta_continuous_dotProduct_right_f95f169b379b
