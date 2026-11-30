-- Prove2me | Theorems.hex_ab.hex_30.Thm_GlobalTheory_Amp_two_mul_pi_pow_le_four_pow
-- name    : GlobalTheory.Amp.two_mul_pi_pow_le_four_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:28:46.834822+00:00
-- url     : https://prove2.me/theorems/ab30ead0-cb51-419f-bad5-574ed02610bb
-- title:
--   Amp: two mul pi pow le four pow
-- statement:
--   The Amp construction uses the two mul pi pow le four pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoMulPiPowLeFourPow.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoMulPiPowLeFourPow.lean#L8-L15

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_b3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoMulPiPowLeFourPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp

theorem GlobalTheory.Amp.two_mul_pi_pow_le_four_pow (k : ℕ) (hk : 3 ≤ k) : 2 * Real.pi ^ k ≤ (4 : ℝ) ^ k := by sorry
