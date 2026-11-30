-- Prove2me | Theorems.hex_d0.hex_24.Thm_GlobalTheory_LocIso_tensor_padicInt_equiv_locOrder
-- name    : GlobalTheory.LocIso.tensor_padicInt_equiv_locOrder
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:13.580132+00:00
-- url     : https://prove2.me/theorems/d024f232-2542-51c0-989c-0a9dbf3f8802
-- title:
--   Loc Iso: tensor padic Int equiv loc Order
-- statement:
--   The Loc Iso construction uses the tensor padic Int equiv loc Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsTensorPadicIntEquivAdjoinOfFreeFinite.lean#L8-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsTensorPadicIntEquivAdjoinOfFreeFinite.lean#L8-L81

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_04.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTensorPadicIntEquivAdjoinOfFreeFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.LKInvGood
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocIso

theorem GlobalTheory.LocIso.tensor_padicInt_equiv_locOrder : ∀ (O : Type) [Ring O] [Module.Free ℤ O] [Module.Finite ℤ O] (ℓ : ℕ) [Fact ℓ.Prime], ∃ ι : O ⊗[ℤ] ℤ_[ℓ] ≃+* locOrder ℓ (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := O)).toRingHom.range, ∀ o : O, (ι (o ⊗ₜ[ℤ] 1) : ℚ_[ℓ] ⊗[ℚ] (ℚ ⊗[ℤ] O)) = (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℤ] o) := by sorry
