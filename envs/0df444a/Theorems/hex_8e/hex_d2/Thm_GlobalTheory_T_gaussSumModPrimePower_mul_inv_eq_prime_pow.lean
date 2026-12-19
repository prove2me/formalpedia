-- Prove2me | Theorems.hex_8e.hex_d2.Thm_GlobalTheory_T_gaussSumModPrimePower_mul_inv_eq_prime_pow
-- name    : GlobalTheory.T.gaussSumModPrimePower_mul_inv_eq_prime_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T16:03:39.784407+00:00
-- url     : https://prove2.me/theorems/8ed292a0-96f7-5147-8018-45943183c80b
-- title:
--   T: gauss Sum Mod Prime Power mul inv eq prime pow
-- statement:
--   The T construction uses the gauss Sum Mod Prime Power mul inv eq prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussSumModPrimePowerMulInvEqPrimePowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussSumModPrimePowerMulInvEqPrimePowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussSumModPrimePowerMulInvEqPrimePow
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_3a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussSumModPrimePowerMulInvEqPrimePowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries GlobalTheory.KZ.Cmp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gaussSumModPrimePower_mul_inv_eq_prime_pow : ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (z : Qbar l) (ψ : DirichletCharacter (Qbar l) (l ^ m)), IsPrimitiveRoot z (l ^ m) → ψ.IsPrimitive → gSum m z ψ * gSum m z⁻¹ ψ⁻¹ = (l : Qbar l) ^ m := by sorry
