-- Prove2me | Theorems.hex_67.hex_21.Thm_GlobalTheory_VolBr_encard_ball_pow_le
-- name    : GlobalTheory.VolBr.encard_ball_pow_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:09.458625+00:00
-- url     : https://prove2.me/theorems/672147a7-e97c-5bfb-9ab6-d63b64f198a8
-- title:
--   Vol Br: encard ball pow le
-- statement:
--   The Vol Br construction uses the encard ball pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSeminormBallPowLeRadiusChange.lean#L77-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSeminormBallPowLeRadiusChange.lean#L77-L134

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_f5.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatedSetCoversSeminormBall
import Definitions.hex_0f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardPowLeEncardSeminormBallDigitSums
import Definitions.hex_20.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallPowLeRadiusChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.VolBr
open GlobalTheory GlobalTheory.VolBr
open Filter Topology

theorem GlobalTheory.VolBr.encard_ball_pow_le : ∀ (G : Type) [AddCommGroup G]
    (Λ : AddSubgroup G) (B : ℝ → Set G), _root_.GlobalTheory.VolBr.IsBallFam Λ B → ∀ (R : ℝ) (Q e : ℕ),
    1 ≤ R → 2 * R + 1 ≤ Q → (B R).Finite →
    (B R).encard ^ e ≤ (B 1).encard ^ e * (B (R * Q ^ e)).encard := by sorry
