-- Prove2me | Theorems.hex_62.hex_a1.Thm_GlobalTheory_TailPrimeSum_sum_log_le
-- name    : GlobalTheory.TailPrimeSum.sum_log_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:29:58.557049+00:00
-- url     : https://prove2.me/theorems/62a1064c-f33d-59cc-b44b-230fa86d873e
-- title:
--   Tail Prime Sum: sum log le
-- statement:
--   The Tail Prime Sum construction uses the sum log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumLevelTailMulLogPrimesLe.lean#L28-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumLevelTailMulLogPrimesLe.lean#L28-L43

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSums
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumLevelTailMulLogPrimesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open GlobalTheory GlobalTheory.TailPrimeSum

theorem GlobalTheory.TailPrimeSum.sum_log_le (Q : Finset ℕ) (x : ℝ) (hx : 0 ≤ x) (hQ : ∀ p ∈ Q, p.Prime)
    (hle : ∀ p ∈ Q, (p : ℝ) ≤ x) : ∑ p ∈ Q, Real.log p ≤ 3 / 2 * x := by sorry
