-- Prove2me | Theorems.hex_7b.hex_d5.Thm_GlobalTheory_T_exists_tensorPadicInt_equiv_adjoin_of_free_finite
-- name    : GlobalTheory.T.exists_tensorPadicInt_equiv_adjoin_of_free_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:54:39.665227+00:00
-- url     : https://prove2.me/theorems/7bd586ae-a838-52a5-b7dd-6d4647ac6598
-- title:
--   T: exists tensor Padic Int equiv adjoin of free finite
-- statement:
--   The T construction uses the exists tensor Padic Int equiv adjoin of free finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsTensorPadicIntEquivAdjoinOfFreeFiniteStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsTensorPadicIntEquivAdjoinOfFreeFiniteStatement.lean#L8-L9

import Mathlib
import Definitions.hex_04.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTensorPadicIntEquivAdjoinOfFreeFinite
import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_d5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTensorPadicIntEquivAdjoinOfFreeFiniteStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_tensorPadicInt_equiv_adjoin_of_free_finite : ∀ (O : Type) [Ring O] [Module.Free ℤ O] [Module.Finite ℤ O] (ℓ : ℕ) [Fact ℓ.Prime], ∃ ι : O ⊗[ℤ] ℤ_[ℓ] ≃+* locOrder ℓ (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := O)).toRingHom.range, ∀ o : O, (ι (o ⊗ₜ[ℤ] 1) : ℚ_[ℓ] ⊗[ℚ] (ℚ ⊗[ℤ] O)) = (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℤ] o) := by sorry
