-- Prove2me | Theorems.hex_8c.hex_fd.Thm_GlobalTheory_T_one_le_norm_mul_pow_ideal
-- name    : GlobalTheory.T.one_le_norm_mul_pow_ideal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:55:18.817832+00:00
-- url     : https://prove2.me/theorems/8cfdc484-4899-4889-a89b-d9f2483d7b5d
-- title:
--   T: one le norm mul pow ideal
-- statement:
--   The T construction uses the one le norm mul pow ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneLeNormMulPowIdealStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneLeNormMulPowIdealStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ad.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeNormMulPowIdeal
import Mathlib
import Definitions.hex_53.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeNormMulPowIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.one_le_norm_mul_pow_ideal : ∀ (K : Type) [Field K] [NumberField K] (I J : Submodule (𝓞 K) K) (hI : I.FG) (hJ : J.FG) (i : ℕ), I ≠ ⊥ → J ≠ ⊥ → (∀ y ∈ I, ∀ b ∈ J, IsIntegral ℤ (b ^ i * y)) → 1 ≤ FractionalIdeal.absNorm (⟨I, FractionalIdeal.isFractional_of_fg hI⟩ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) * FractionalIdeal.absNorm (⟨J, FractionalIdeal.isFractional_of_fg hJ⟩ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ i := by sorry
