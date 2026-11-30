-- Prove2me | Theorems.hex_ac.hex_1a.Thm_GlobalTheory_CapelliWeyl_sum_perm_of_not_injective
-- name    : GlobalTheory.CapelliWeyl.sum_perm_of_not_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:56:05.187042+00:00
-- url     : https://prove2.me/theorems/ac1af59d-a751-5ef5-b82d-b94bf88f3015
-- title:
--   Capelli Weyl: sum perm of not injective
-- statement:
--   The Capelli Weyl construction uses the sum perm of not injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumPermOfNotInjective.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumPermOfNotInjective.lean#L7-L18

import Mathlib
import Definitions.hex_4b.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliMain
import Definitions.hex_c9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumPermOfNotInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial MeasureTheory
open GlobalTheory GlobalTheory.CapelliWeyl

theorem GlobalTheory.CapelliWeyl.sum_perm_of_not_injective {M : Type} [AddCommMonoid M] {n : ℕ}
    (F : (Fin n → Fin n) → M) (hF : ∀ s, ¬ Function.Injective s → F s = 0) :
    ∑ s, F s = ∑ p : Equiv.Perm (Fin n), F p := by sorry
