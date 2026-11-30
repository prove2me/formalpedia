-- Prove2me | Theorems.hex_8d.hex_68.Thm_GlobalTheory_FiveFactors_sum_Ioc_half
-- name    : GlobalTheory.FiveFactors.sum_Ioc_half
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:15:56.179187+00:00
-- url     : https://prove2.me/theorems/8d687fa1-375b-5f38-af4d-fe690d9d9a76
-- title:
--   Five Factors: sum Ioc half
-- statement:
--   The Five Factors construction uses the sum Ioc half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdFiveFactorsHermitianVolume.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdFiveFactorsHermitianVolume.lean#L16-L23

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_36.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdFiveFactorsHermitianVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FiveFactors

theorem GlobalTheory.FiveFactors.sum_Ioc_half (m n : ℕ) (h : m ≤ n) :
    ∑ M ∈ Finset.Ioc m n, ((M : ℝ) - 1 / 2) = ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) / 2 := by sorry
