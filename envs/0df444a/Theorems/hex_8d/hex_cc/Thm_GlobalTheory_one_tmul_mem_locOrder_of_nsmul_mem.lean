-- Prove2me | Theorems.hex_8d.hex_cc.Thm_GlobalTheory_one_tmul_mem_locOrder_of_nsmul_mem
-- name    : GlobalTheory.one_tmul_mem_locOrder_of_nsmul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:39.090228+00:00
-- url     : https://prove2.me/theorems/8dcc0d83-b183-5cd5-8e2a-6e8312427d9b
-- title:
--   Global Theory: one tmul mem loc Order of nsmul mem
-- statement:
--   The Global Theory construction uses the one tmul mem loc Order of nsmul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitSectionAvoidPrime.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitSectionAvoidPrime.lean#L8-L32

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_7a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitSectionAvoidPrime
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
open GlobalTheory

theorem GlobalTheory.one_tmul_mem_locOrder_of_nsmul_mem : ∀ {B : Type} [Ring B] [Algebra ℚ B] (OB : Subring B) (b : B) (m : ℕ),
    0 < m → (m : B) * b ∈ OB → ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ m →
    (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] b ∈ locOrder ℓ OB := by sorry
