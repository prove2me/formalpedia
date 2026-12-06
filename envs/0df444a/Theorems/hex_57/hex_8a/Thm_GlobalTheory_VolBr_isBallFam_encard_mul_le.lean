-- Prove2me | Theorems.hex_57.hex_8a.Thm_GlobalTheory_VolBr_isBallFam_encard_mul_le
-- name    : GlobalTheory.VolBr.isBallFam_encard_mul_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:08.736009+00:00
-- url     : https://prove2.me/theorems/578a4b8d-77e5-5eb7-83d0-154514d8f1e1
-- title:
--   Vol Br: is Ball Fam encard mul le
-- statement:
--   The Vol Br construction uses the is Ball Fam encard mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSeminormBallMulLeConvexity.lean#L79-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSeminormBallMulLeConvexity.lean#L79-L89

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_f5.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatedSetCoversSeminormBall
import Definitions.hex_1a.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallMulLeConvexity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Filter Topology GlobalTheory.VolBr
open GlobalTheory GlobalTheory.VolBr
set_option autoImplicit false
open Filter Topology

theorem GlobalTheory.VolBr.isBallFam_encard_mul_le : ∀ (G : Type) [AddCommGroup G]
    (Λ : AddSubgroup G) (B : ℝ → Set G), _root_.GlobalTheory.VolBr.IsBallFam Λ B → ∀ n : ℕ, 0 < n →
    (B n).Finite →
    (B n).encard * (B (n / 2)).encard ≤ (B 1).encard * (B (n ^ 2 + n / 2)).encard := by sorry
