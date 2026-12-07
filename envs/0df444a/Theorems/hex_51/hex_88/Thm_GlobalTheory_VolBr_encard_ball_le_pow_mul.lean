-- Prove2me | Theorems.hex_51.hex_88.Thm_GlobalTheory_VolBr_encard_ball_le_pow_mul
-- name    : GlobalTheory.VolBr.encard_ball_le_pow_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:13:29.83433+00:00
-- url     : https://prove2.me/theorems/51886c9c-c9ac-5adf-ba94-1dd59f060799
-- title:
--   Vol Br: encard ball le pow mul
-- statement:
--   The Vol Br construction uses the encard ball le pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSeminormBallLePowMulSmaller.lean#L132-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSeminormBallLePowMulSmaller.lean#L132-L146

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_bd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallLePowMulSmaller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.VolBr
set_option autoImplicit false
open GlobalTheory GlobalTheory.VolBr

theorem GlobalTheory.VolBr.encard_ball_le_pow_mul : ∀ (G : Type) [AddCommGroup G] [IsAddTorsionFree G] (Λ : AddSubgroup G) (B : ℝ → Set G),
    IsBallFam Λ B → ∀ (R : ℝ) (q r : ℕ), 0 < q →
    (∀ (n : ℕ) (e : Fin n → G), LinearIndependent ℤ e → (∀ j, e j ∈ B R) → n ≤ r) →
    (B R).encard ≤ ((q ^ r : ℕ) : ℕ∞) * (B (2 * R / q)).encard := by sorry
