-- Prove2me | Theorems.hex_ae.hex_f6.Thm_GlobalTheory_T_exists_normal_local_domain_over_henselian_prime
-- name    : GlobalTheory.T.exists_normal_local_domain_over_henselian_prime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:32:15.481448+00:00
-- url     : https://prove2.me/theorems/aef648ff-cd2a-566b-8984-67c8128b5e32
-- title:
--   T: exists normal local domain over henselian prime
-- statement:
--   The T construction uses the exists normal local domain over henselian prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalLocalDomainOverHenselianPrimeStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalLocalDomainOverHenselianPrimeStatement.lean#L8-L10

import Mathlib
import Definitions.hex_29.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalLocalDomainOverHenselianPrime
import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_00.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalLocalDomainOverHenselianPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_normal_local_domain_over_henselian_prime : ∀ (A : Type) [CommRing A] [HenselianLocalRing A] (𝔭 : Ideal A) [𝔭.IsPrime],
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : IsIntegrallyClosed S) (_ : IsLocalRing S) (f : A →+* S), f.IsIntegral ∧ RingHom.ker f = 𝔭 := by sorry
