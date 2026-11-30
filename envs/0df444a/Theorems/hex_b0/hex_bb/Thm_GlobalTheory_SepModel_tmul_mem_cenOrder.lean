-- Prove2me | Theorems.hex_b0.hex_bb.Thm_GlobalTheory_SepModel_tmul_mem_cenOrder
-- name    : GlobalTheory.SepModel.tmul_mem_cenOrder
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:28:39.591816+00:00
-- url     : https://prove2.me/theorems/b0bb6daf-001d-4439-a9a6-6ee3dd2e2571
-- title:
--   Sep Model: tmul mem cen Order
-- statement:
--   The Sep Model construction uses the tmul mem cen Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CycleListPermInvariant.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CycleListPermInvariant.lean#L8-L22

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CycleListPermInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.LKInvGood
open GlobalTheory GlobalTheory.SepModel

theorem GlobalTheory.SepModel.tmul_mem_cenOrder {F : Type} [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] {N : ℕ}
    (hN : ¬ ℓ ∣ N) {c : F} (hc : IsIntegral ℤ ((N : F) * c)) :
    (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] c ∈ cenOrder ℓ F := by sorry
