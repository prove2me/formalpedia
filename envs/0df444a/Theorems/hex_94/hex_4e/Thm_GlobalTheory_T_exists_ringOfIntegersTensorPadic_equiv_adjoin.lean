-- Prove2me | Theorems.hex_94.hex_4e.Thm_GlobalTheory_T_exists_ringOfIntegersTensorPadic_equiv_adjoin
-- name    : GlobalTheory.T.exists_ringOfIntegersTensorPadic_equiv_adjoin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:54:30.599499+00:00
-- url     : https://prove2.me/theorems/944ef5e6-c2ea-58a8-936e-7e760be9d384
-- title:
--   T: exists ring Of Integers Tensor Padic equiv adjoin
-- statement:
--   The T construction uses the exists ring Of Integers Tensor Padic equiv adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRingOfIntegersTensorPadicEquivAdjoinStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRingOfIntegersTensorPadicEquivAdjoinStatement.lean#L8-L9

import Mathlib
import Definitions.hex_66.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingOfIntegersTensorPadicEquivAdjoin
import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_66.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingOfIntegersTensorPadicEquivAdjoinStatement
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

theorem GlobalTheory.T.exists_ringOfIntegersTensorPadic_equiv_adjoin : ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime], ∃ κ : 𝓞 F ⊗[ℤ] ℤ_[ℓ] ≃+* cenOrder ℓ F, ∀ c : 𝓞 F, (κ (c ⊗ₜ[ℤ] 1) : ℚ_[ℓ] ⊗[ℚ] F) = (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (c : F) := by sorry
