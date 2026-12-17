-- Prove2me | Theorems.hex_55.hex_a2.Thm_GlobalTheory_LineForm_hs_term_rec
-- name    : GlobalTheory.LineForm.hs_term_rec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:20:08.085559+00:00
-- url     : https://prove2.me/theorems/55a2acfd-c741-5722-a449-e8b8fcce7f44
-- title:
--   Line Form: hs term rec
-- statement:
--   The Line Form construction uses the hs term rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompleteSymmetricMulDifference.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompleteSymmetricMulDifference.lean#L10-L30

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_af.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteSymmetricMulDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.LineForm
open GlobalTheory GlobalTheory.LineForm

theorem GlobalTheory.LineForm.hs_term_rec (k j : ℕ) (hj : j ≤ k) :
    (C ((-1) ^ (j + 1) * ((k + 2 - (j + 1)).choose (j + 1) : ℝ)) * X 0 ^ (k + 2 - 2 * (j + 1)) * X 1 ^ (j + 1) :
        MvPolynomial (Fin 2) ℝ) =
      X 0 * (C ((-1) ^ (j + 1) * ((k + 1 - (j + 1)).choose (j + 1) : ℝ)) * X 0 ^ (k + 1 - 2 * (j + 1)) * X 1 ^ (j + 1)) -
        X 1 * (C ((-1) ^ j * ((k - j).choose j : ℝ)) * X 0 ^ (k - 2 * j) * X 1 ^ j) := by sorry
