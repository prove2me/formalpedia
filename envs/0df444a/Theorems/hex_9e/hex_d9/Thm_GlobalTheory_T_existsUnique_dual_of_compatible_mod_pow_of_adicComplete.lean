-- Prove2me | Theorems.hex_9e.hex_d9.Thm_GlobalTheory_T_existsUnique_dual_of_compatible_mod_pow_of_adicComplete
-- name    : GlobalTheory.T.existsUnique_dual_of_compatible_mod_pow_of_adicComplete
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:40:46.361784+00:00
-- url     : https://prove2.me/theorems/9ed9b367-8d52-58a6-9013-170cf443e36a
-- title:
--   T: exists Unique dual of compatible mod pow of adic Complete
-- statement:
--   The T construction uses the exists Unique dual of compatible mod pow of adic Complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueDualOfCompatibleModPowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueDualOfCompatibleModPowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualOfCompatibleModPow
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_81.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualOfCompatibleModPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.existsUnique_dual_of_compatible_mod_pow_of_adicComplete : ∀ (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] (a : O) [IsAdicComplete (Ideal.span {a}) O] (u : ∀ n : ℕ, M →ₗ[O] O ⧸ Ideal.span {a ^ n}), (∀ n w (x : O), u (n + 1) w = Ideal.Quotient.mk _ x → u n w = Ideal.Quotient.mk _ x) → ∃! l : Module.Dual O M, ∀ n w, Ideal.Quotient.mk _ (l w) = u n w := by sorry
