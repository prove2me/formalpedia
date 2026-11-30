-- Prove2me | Theorems.hex_51.hex_81.Thm_GlobalTheory_GapSum_sum_symm_half
-- name    : GlobalTheory.GapSum.sum_symm_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:09.499745+00:00
-- url     : https://prove2.me/theorems/5181f631-a221-472c-b849-eff1672ffd55
-- title:
--   Gap Sum: sum symm half
-- statement:
--   The Gap Sum construction uses the sum symm half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HsLeWeightedSumBlockVariancesOfGap.lean#L45-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HsLeWeightedSumBlockVariancesOfGap.lean#L45-L60

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_25.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsLeWeightedSumBlockVariancesOfGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.GapSum

theorem GlobalTheory.GapSum.sum_symm_half {n : ℕ} (N : Fin n → Fin n → ℝ) (hs : ∀ a b, N a b = N b a)
    (h0 : ∀ a, N a a = 0) :
    ∑ a, ∑ b, N a b = 2 * ∑ a, ∑ b, if b < a then N a b else 0 := by sorry
