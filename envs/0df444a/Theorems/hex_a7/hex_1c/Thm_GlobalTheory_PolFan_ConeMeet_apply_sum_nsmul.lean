-- Prove2me | Theorems.hex_a7.hex_1c.Thm_GlobalTheory_PolFan_ConeMeet_apply_sum_nsmul
-- name    : GlobalTheory.PolFan.ConeMeet.apply_sum_nsmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:52:44.388529+00:00
-- url     : https://prove2.me/theorems/a71c573a-5802-521d-a205-0756ae0721a2
-- title:
--   Cone Meet: apply sum nsmul
-- statement:
--   The Cone Meet construction uses the apply sum nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemOfCoeffNeZero.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemOfCoeffNeZero.lean#L48-L50

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_4e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemOfCoeffNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Toroidal GlobalTheory.LocM
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.ConeMeet
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X] {m m' : ℕ}

theorem GlobalTheory.PolFan.ConeMeet.apply_sum_nsmul {L : Type} [AddCommGroup L] (F : L →ₗ[ℤ] ℤ) {p : ℕ} (n : Fin p → ℕ) (v : Fin p → L) :
    F (∑ j, n j • v j) = ∑ j, (n j : ℤ) * F (v j) := by sorry
