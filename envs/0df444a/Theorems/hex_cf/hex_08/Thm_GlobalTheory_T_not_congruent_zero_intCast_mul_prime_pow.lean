-- Prove2me | Theorems.hex_cf.hex_08.Thm_GlobalTheory_T_not_congruent_zero_intCast_mul_prime_pow
-- name    : GlobalTheory.T.not_congruent_zero_intCast_mul_prime_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T13:52:13.826697+00:00
-- url     : https://prove2.me/theorems/cf0832b9-6141-5a16-a6ab-c696b9ad8c42
-- title:
--   T: not congruent zero int Cast mul prime pow
-- statement:
--   The T construction uses the not congruent zero int Cast mul prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NotCongruentZeroIntCastMulPrimePowStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NotCongruentZeroIntCastMulPrimePowStatement.lean#L9-L10

import Mathlib
import Definitions.hex_cc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NotCongruentZeroIntCastMulPrimePow
import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NotCongruentZeroIntCastMulPrimePowStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.not_congruent_zero_intCast_mul_prime_pow : ∀ (l : ℕ) [Fact l.Prime] (t k : ℕ) (d : ℤ), d ≠ 0 → |d| < (l : ℤ) ^ t → ¬ Cg (t + k) ((d : Qbar l) * ((l : ℕ) : Qbar l) ^ k) 0 := by sorry
