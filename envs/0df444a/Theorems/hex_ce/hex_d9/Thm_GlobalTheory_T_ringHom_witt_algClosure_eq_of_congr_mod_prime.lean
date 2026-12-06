-- Prove2me | Theorems.hex_ce.hex_d9.Thm_GlobalTheory_T_ringHom_witt_algClosure_eq_of_congr_mod_prime
-- name    : GlobalTheory.T.ringHom_witt_algClosure_eq_of_congr_mod_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:38:31.350815+00:00
-- url     : https://prove2.me/theorems/ced91ad8-d9f5-51f7-b1c1-3a03f6654268
-- title:
--   T: ring Hom witt alg Closure eq of congr mod prime
-- statement:
--   The T construction uses the ring Hom witt alg Closure eq of congr mod prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RingHomWittAlgClosureEqOfCongrModPrimeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RingHomWittAlgClosureEqOfCongrModPrimeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_35.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingHomWittAlgClosureEqOfCongrModPrime
import Mathlib
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_11.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingHomWittAlgClosureEqOfCongrModPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ringHom_witt_algClosure_eq_of_congr_mod_prime : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (W : Type) [CommRing W], 0 < n → (∀ x : W, (p : W) ∣ x ^ (p ^ n) - x) → ∀ f g : W →+* Formalism.L2.G.Pend.WW p, (∀ x, (p : Formalism.L2.G.Pend.WW p) ∣ f x - g x) → f = g := by sorry
