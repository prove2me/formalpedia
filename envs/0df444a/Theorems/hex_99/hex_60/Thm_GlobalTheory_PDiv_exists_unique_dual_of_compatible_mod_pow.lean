-- Prove2me | Theorems.hex_99.hex_60.Thm_GlobalTheory_PDiv_exists_unique_dual_of_compatible_mod_pow
-- name    : GlobalTheory.PDiv.exists_unique_dual_of_compatible_mod_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:46:16.297487+00:00
-- url     : https://prove2.me/theorems/9960a043-97ee-5c6b-9aa0-edf2a7edf61f
-- title:
--   PDiv: exists unique dual of compatible mod pow
-- statement:
--   The PDiv construction uses the exists unique dual of compatible mod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueDualOfCompatibleModPow.lean#L8-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueDualOfCompatibleModPow.lean#L8-L59

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_b4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualOfCompatibleModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.PDiv

theorem GlobalTheory.PDiv.exists_unique_dual_of_compatible_mod_pow :
    ∀ (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] (a : O)
      [IsAdicComplete (Ideal.span {a}) O] (u : ∀ n : ℕ, M →ₗ[O] O ⧸ Ideal.span {a ^ n}),
      (∀ n w (x : O), u (n + 1) w = Ideal.Quotient.mk _ x → u n w = Ideal.Quotient.mk _ x) →
      ∃! l : Module.Dual O M, ∀ n w, Ideal.Quotient.mk _ (l w) = u n w := by sorry
