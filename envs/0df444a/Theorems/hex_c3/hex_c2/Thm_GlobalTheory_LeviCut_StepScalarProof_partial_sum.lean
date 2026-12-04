-- Prove2me | Theorems.hex_c3.hex_c2.Thm_GlobalTheory_LeviCut_StepScalarProof_partial_sum
-- name    : GlobalTheory.LeviCut.StepScalarProof.partial_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:36:33.120561+00:00
-- url     : https://prove2.me/theorems/c3c2c728-c7bd-5423-b78c-39d38bc92c10
-- title:
--   Step Scalar Proof: partial sum
-- statement:
--   The Step Scalar Proof construction uses the partial sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorValueHighestWeightVector.lean#L87-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorValueHighestWeightVector.lean#L87-L111

import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_41.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorValueHighestWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.StepScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem GlobalTheory.LeviCut.StepScalarProof.partial_sum (n j : ℕ) :
    ∀ K : ℕ, ((n : ℚ) + j + 1) * ∑ k ∈ Finset.range (K + 1),
        (-1 : ℚ) ^ k * (j.factorial : ℚ) * (∏ t ∈ Finset.range k, ((n : ℚ) - t)) / ((k + j + 1).factorial : ℚ) =
      1 + (-1 : ℚ) ^ K * (j.factorial : ℚ) * (∏ t ∈ Finset.range (K + 1), ((n : ℚ) - t)) /
        ((K + j + 1).factorial : ℚ) := by sorry
