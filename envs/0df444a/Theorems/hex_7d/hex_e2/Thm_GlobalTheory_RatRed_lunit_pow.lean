-- Prove2me | Theorems.hex_7d.hex_e2.Thm_GlobalTheory_RatRed_lunit_pow
-- name    : GlobalTheory.RatRed.lunit_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:38:03.202632+00:00
-- url     : https://prove2.me/theorems/7de2b6fd-a812-4a03-9e5f-abfc6719433c
-- title:
--   Rat Red: lunit pow
-- statement:
--   The Rat Red construction uses the lunit pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvolutionNormClassRemoveRationalFactor.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvolutionNormClassRemoveRationalFactor.lean#L35-L38

import Mathlib
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvolutionNormClassRemoveRationalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RatRed

theorem GlobalTheory.RatRed.lunit_pow {ℓ : ℕ} (hℓ : ℓ.Prime) {r : ℚ} (hr : LUnit ℓ r) (k : ℕ) : LUnit ℓ (r ^ k) := by sorry
