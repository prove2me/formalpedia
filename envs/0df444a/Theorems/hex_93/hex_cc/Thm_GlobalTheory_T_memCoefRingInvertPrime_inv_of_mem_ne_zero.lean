-- Prove2me | Theorems.hex_93.hex_cc.Thm_GlobalTheory_T_memCoefRingInvertPrime_inv_of_mem_ne_zero
-- name    : GlobalTheory.T.memCoefRingInvertPrime_inv_of_mem_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T12:16:19.006262+00:00
-- url     : https://prove2.me/theorems/93cca074-4564-55de-81d0-a6facadfa98f
-- title:
--   T: mem Coef Ring Invert Prime inv of mem ne zero
-- statement:
--   The T construction uses the mem Coef Ring Invert Prime inv of mem ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemCoefRingInvertPrimeInvOfMemNeZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemCoefRingInvertPrimeInvOfMemNeZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCoefRingInvertPrimeInvOfMemNeZero
import Definitions.hex_14.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfForallNormLe
import Definitions.hex_46.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCoefRingInvertPrimeInvOfMemNeZeroStatement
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

theorem GlobalTheory.T.memCoefRingInvertPrime_inv_of_mem_ne_zero : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (d : Qbar l), d ∈ c.O → d ≠ 0 → MemE c d⁻¹ := by sorry
