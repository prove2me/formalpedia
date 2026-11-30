-- Prove2me | Theorems.hex_c5.hex_4c.Thm_P2M_GlobalTheory_UStab__U_inv_val_8f7407d7ab28
-- name    : P2M_GlobalTheory_UStab__U_inv_val_8f7407d7ab28
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:25.871903+00:00
-- url     : https://prove2.me/theorems/c54cbead-9fb7-5694-bda4-84ba5fc49916
-- title:
--   P2 M Global Theory UStab  U inv val 8f7407d7ab28: P2 M Global Theory UStab  U inv val 8f7407d7ab28
-- statement:
--   The P2 M Global Theory UStab  U inv val 8f7407d7ab28 construction uses the P2 M Global Theory UStab  U inv val 8f7407d7ab28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryConjugateLocal.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryConjugateLocal.lean#L69-L70

import Mathlib
import Definitions.hex_5b.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LandherrCSA
import Definitions.hex_39.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryConjugateLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UStab
open GlobalTheory.HermCSA
open scoped TensorProduct
variable {R : Type} [Ring R] (σ : R →+ R)

theorem P2M_GlobalTheory_UStab__U_inv_val_8f7407d7ab28 (hm : ∀ x y, σ (x * y) = σ y * σ x) (hi : ∀ x, σ (σ x) = x) (u : Rˣ) :
    σ (↑u⁻¹ : R) = ↑(σU σ hm hi u)⁻¹ := by sorry

alias «GlobalTheory».«UStab».«σU_inv_val» := P2M_GlobalTheory_UStab__U_inv_val_8f7407d7ab28
