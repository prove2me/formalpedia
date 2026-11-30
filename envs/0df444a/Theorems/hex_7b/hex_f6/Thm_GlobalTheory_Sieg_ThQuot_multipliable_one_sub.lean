-- Prove2me | Theorems.hex_7b.hex_f6.Thm_GlobalTheory_Sieg_ThQuot_multipliable_one_sub
-- name    : GlobalTheory.Sieg.ThQuot.multipliable_one_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:24:53.585538+00:00
-- url     : https://prove2.me/theorems/7bf65864-ea12-44c5-9883-a0614d664af7
-- title:
--   Th Quot: multipliable one sub
-- statement:
--   The Th Quot construction uses the multipliable one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedThetaQProductEqOddThetaProductQuotient.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedThetaQProductEqOddThetaProductQuotient.lean#L33-L39

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_aa.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedThetaQProductEqOddThetaProductQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.ThQuot

theorem GlobalTheory.Sieg.ThQuot.multipliable_one_sub {q : ℂ} (hq : ‖q‖ < 1) (t : ℂ) :
    Multipliable (fun n : ℕ => 1 - q ^ (n + 1) * t) := by sorry
