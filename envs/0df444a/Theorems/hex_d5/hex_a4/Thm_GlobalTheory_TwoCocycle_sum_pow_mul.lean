-- Prove2me | Theorems.hex_d5.hex_a4.Thm_GlobalTheory_TwoCocycle_sum_pow_mul
-- name    : GlobalTheory.TwoCocycle.sum_pow_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:42:20.953971+00:00
-- url     : https://prove2.me/theorems/d5a4bcb8-a347-4250-81e8-a72f6b543982
-- title:
--   Two Cocycle: sum pow mul
-- statement:
--   The Two Cocycle construction uses the sum pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricTwoCocycleSumPowMul.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricTwoCocycleSumPowMul.lean#L16-L29

import Mathlib
import Definitions.hex_c2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricTwoCocycleSumPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TwoCocycle

theorem GlobalTheory.TwoCocycle.sum_pow_mul (Γ D : Type) [CommGroup Γ] [AddCommGroup D] (c : Γ → Γ → D)
    (hs : ∀ x y, c x y = c y x)
    (hc : ∀ x y z, c y z - c (x * y) z + c x (y * z) - c x y = 0) (n : ℕ) (x y : Γ) :
    ∑ i ∈ Finset.range n, c ((x * y) ^ i) (x * y) + n • c x y =
      ∑ i ∈ Finset.range n, c (x ^ i) x + ∑ i ∈ Finset.range n, c (y ^ i) y
        + c (x ^ n) (y ^ n) - c 1 1 := by sorry
