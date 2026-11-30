-- Prove2me | Theorems.hex_d6.hex_ac.Thm_GlobalTheory_ZModFlat_exists_mul_eq_zero_of_smul_eq_zero
-- name    : GlobalTheory.ZModFlat.exists_mul_eq_zero_of_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:16:58.30656+00:00
-- url     : https://prove2.me/theorems/d6acc82e-8a5e-518a-97fb-fff16df4ad7f
-- title:
--   ZMod Flat: exists mul eq zero of smul eq zero
-- statement:
--   The ZMod Flat construction uses the exists mul eq zero of smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulEqZeroOfSmulEqZero.lean#L9-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulEqZeroOfSmulEqZero.lean#L9-L40

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_29.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulEqZeroOfSmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.ZModFlat
open scoped TensorProduct

theorem GlobalTheory.ZModFlat.exists_mul_eq_zero_of_smul_eq_zero (q : ℕ) [NeZero q] (M : Type 1) [AddCommGroup M]
    [Module (ULift.{1} (ZMod q)) M]
    (hdiv : ∀ d e : ℕ, d * e = q → ∀ x : M, d • x = 0 → ∃ y : M, x = e • y)
    (a : ULift.{1} (ZMod q)) (y : M) (hy : a • y = 0) :
    ∃ e : ℕ, (e : ULift.{1} (ZMod q)) * a = 0 ∧ ∃ z : M, y = e • z := by sorry
