-- Prove2me | Theorems.hex_94.hex_e9.Thm_GlobalTheory_free_of_principal_maximalIdeal_of_ker_smul_le
-- name    : GlobalTheory.free_of_principal_maximalIdeal_of_ker_smul_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:40.226861+00:00
-- url     : https://prove2.me/theorems/94e9404a-f86c-5ba1-965c-361fc9df25ac
-- title:
--   Global Theory: free of principal maximal Ideal of ker smul le
-- statement:
--   The Global Theory construction uses the free of principal maximal Ideal of ker smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeOfPrincipalMaximalIdealOfKerSmulLe.lean#L7-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeOfPrincipalMaximalIdealOfKerSmulLe.lean#L7-L55

import Mathlib
import Definitions.hex_bc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfPrincipalMaximalIdealOfKerSmulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.free_of_principal_maximalIdeal_of_ker_smul_le :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (x : R),
      IsLocalRing.maximalIdeal R = Ideal.span {x} →
      ∀ (N : Type 1) [AddCommGroup N] [Module R N], Module.Finite R N →
        (∀ n : N, x • n = 0 → n ∈ Ideal.span {a : R | x * a = 0} • (⊤ : Submodule R N)) →
        Module.Free R N := by sorry
