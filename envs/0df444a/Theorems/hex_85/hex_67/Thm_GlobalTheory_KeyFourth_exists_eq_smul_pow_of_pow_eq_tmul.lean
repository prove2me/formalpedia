-- Prove2me | Theorems.hex_85.hex_67.Thm_GlobalTheory_KeyFourth_exists_eq_smul_pow_of_pow_eq_tmul
-- name    : GlobalTheory.KeyFourth.exists_eq_smul_pow_of_pow_eq_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:44:34.240205+00:00
-- url     : https://prove2.me/theorems/856774ff-ce65-501f-a77c-198b66760365
-- title:
--   Key Fourth: exists eq smul pow of pow eq tmul
-- statement:
--   The Key Fourth construction uses the exists eq smul pow of pow eq tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBaseFieldMultipleOfNthRootComplexification.lean#L23-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBaseFieldMultipleOfNthRootComplexification.lean#L23-L92

import Mathlib
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KchMul
import Definitions.hex_ef.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankFixedSubmoduleComplexification
import Definitions.hex_f5.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseFieldMultipleOfNthRootComplexification
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.KeyFourth

theorem GlobalTheory.KeyFourth.exists_eq_smul_pow_of_pow_eq_tmul :
    ∀ (K : Type) [Field K] [Algebra K ℂ] (A : Type) [CommRing A] [Algebra K A]
      [IsDomain (ℂ ⊗[K] A)] (n : ℕ) (w : ℂ ⊗[K] A) (C : ℂ) (u : A), 0 < n → C ≠ 0 → u ≠ 0 →
      w ^ n = C ⊗ₜ[K] u → ∃ (a : K) (b : A), a ≠ 0 ∧ u = a • b ^ n := by sorry
