-- Prove2me | Theorems.hex_91.hex_38.Thm_GlobalTheory_T_exists_strictlyHenselian_indEtale_over_prime
-- name    : GlobalTheory.T.exists_strictlyHenselian_indEtale_over_prime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:40:34.368809+00:00
-- url     : https://prove2.me/theorems/91386fdb-66dd-5f6f-8acf-27457eb0630a
-- title:
--   T: exists strictly Henselian ind Etale over prime
-- statement:
--   The T construction uses the exists strictly Henselian ind Etale over prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStrictlyHenselianIndEtaleOverPrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStrictlyHenselianIndEtaleOverPrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_83.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictlyHenselianIndEtaleOverPrime
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_56.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictlyHenselianIndEtaleOverPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_strictlyHenselian_indEtale_over_prime : ∀ (A : Type) [CommRing A] (p : Ideal A) [p.IsPrime], ∃ (O : Type) (_ : CommRing O) (_ : Algebra A O) (_ : IsLocalRing O), SH O ∧ IndEt A O ∧ (IsLocalRing.maximalIdeal O).comap (algebraMap A O) = p := by sorry
