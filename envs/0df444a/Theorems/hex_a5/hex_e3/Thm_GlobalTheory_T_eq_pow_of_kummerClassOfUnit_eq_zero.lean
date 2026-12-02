-- Prove2me | Theorems.hex_a5.hex_e3.Thm_GlobalTheory_T_eq_pow_of_kummerClassOfUnit_eq_zero
-- name    : GlobalTheory.T.eq_pow_of_kummerClassOfUnit_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:59:53.763023+00:00
-- url     : https://prove2.me/theorems/a5e3e471-dd47-5a09-9331-02b3b29cd821
-- title:
--   T: eq pow of kummer Class Of Unit eq zero
-- statement:
--   The T construction uses the eq pow of kummer Class Of Unit eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqPowOfKummerClassOfUnitEqZeroStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqPowOfKummerClassOfUnitEqZeroStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqPowOfKummerClassOfUnitEqZero
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_9b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqPowOfKummerClassOfUnitEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_pow_of_kummerClassOfUnit_eq_zero : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A], IsUnit (q : A) → ∀ u : (Γ(Spec (CommRingCat.of A), ⊤))ˣ, kum q u = 0 → ∃ v, u = v ^ q := by sorry
