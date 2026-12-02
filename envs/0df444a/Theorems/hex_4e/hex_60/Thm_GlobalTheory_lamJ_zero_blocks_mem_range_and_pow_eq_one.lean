-- Prove2me | Theorems.hex_4e.hex_60.Thm_GlobalTheory_lamJ_zero_blocks_mem_range_and_pow_eq_one
-- name    : GlobalTheory.lamJ_zero_blocks_mem_range_and_pow_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T13:11:23.634592+00:00
-- url     : https://prove2.me/theorems/4e60ee22-28a1-5a27-b22e-7895aa3dc046
-- title:
--   Global Theory: lam J zero blocks mem range and pow eq one
-- statement:
--   The Global Theory construction uses the lam J zero blocks mem range and pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelCharacterNoBlocksPthRootOfUnity.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelCharacterNoBlocksPthRootOfUnity.lean#L11-L19

import Mathlib
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_50.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ComplexRootOfUnityMemRangeOfIsPrimitiveRoot
import Definitions.hex_70.hex_85.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelCharacterNoBlocksPthRootOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.lamJ_zero_blocks_mem_range_and_pow_eq_one :
    ∀ (k K : Type) [Field k] [Field K] (s : K →+* ℂ) (p : ℕ), p.Prime → (p : k) = 0 → (∃ ζ : K, IsPrimitiveRoot ζ p) → ∀ (n : ℕ) (ψ : AddChar k ℂ) (χ : ℕ → MulChar k ℂ) (a t skip : ℕ) (M : Matrix (Fin n) (Fin n) k), (∃ r : K, s r = lamJ ψ χ a t 0 skip M) ∧ lamJ ψ χ a t 0 skip M ^ p = 1 := by sorry
