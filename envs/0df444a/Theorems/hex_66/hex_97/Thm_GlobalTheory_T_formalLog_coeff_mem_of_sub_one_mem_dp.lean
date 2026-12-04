-- Prove2me | Theorems.hex_66.hex_97.Thm_GlobalTheory_T_formalLog_coeff_mem_of_sub_one_mem_dp
-- name    : GlobalTheory.T.formalLog_coeff_mem_of_sub_one_mem_dp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:18:50.346762+00:00
-- url     : https://prove2.me/theorems/66970bca-c591-5d99-92b8-143421a13fb0
-- title:
--   T: formal Log coeff mem of sub one mem dp
-- statement:
--   The T construction uses the formal Log coeff mem of sub one mem dp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalLogCoeffMemOfSubOneMemDpStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalLogCoeffMemOfSubOneMemDpStatement.lean#L7-L8

import Mathlib
import Definitions.hex_81.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalLogCoeffMemOfSubOneMemDp
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_57.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalLogCoeffMemOfSubOneMemDpStatement
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.formalLog_coeff_mem_of_sub_one_mem_dp : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] [Algebra ℚ Q] (θ : B →+* O), IsFrame p Q θ → ∀ J : Ideal B, (∀ x ∈ J, ∃ y ∈ J, x ^ p = p * y) → ∀ (σ : Type) (h : MvPowerSeries σ B), constantCoeff h = 1 → (∀ α, coeff α (h - 1) ∈ J) → In J (formalLog (map (algebraMap B Q) h)) := by sorry
