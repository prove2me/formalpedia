-- Prove2me | Theorems.hex_ba.hex_8d.Thm_GlobalTheory_FixedOfPower_ringHom_apply_eq_pow
-- name    : GlobalTheory.FixedOfPower.ringHom_apply_eq_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:38:41.070441+00:00
-- url     : https://prove2.me/theorems/ba8d6c96-476b-4363-ae8f-baeca0d4d9b0
-- title:
--   Fixed Of Power: ring Hom apply eq pow
-- statement:
--   The Fixed Of Power construction uses the ring Hom apply eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomApplyEqPow.lean#L33-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomApplyEqPow.lean#L33-L60

import Mathlib
import Definitions.hex_5c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomApplyEqPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FixedOfPower
open Polynomial

theorem GlobalTheory.FixedOfPower.ringHom_apply_eq_pow {k : Type} [Field k] (p : ℕ) [Fact (Nat.Prime p)] [CharP k p]
    (τ : k →+* k) (N : ℕ) (hN : 0 < N) (z : k) (hz : z ^ p ^ N = z) :
    ∃ e : ℕ, τ z = z ^ p ^ e := by sorry
