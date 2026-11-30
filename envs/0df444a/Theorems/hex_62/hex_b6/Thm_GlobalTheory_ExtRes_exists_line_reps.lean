-- Prove2me | Theorems.hex_62.hex_b6.Thm_GlobalTheory_ExtRes_exists_line_reps
-- name    : GlobalTheory.ExtRes.exists_line_reps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:59:49.323728+00:00
-- url     : https://prove2.me/theorems/62b65ae4-a614-4caf-9c60-5355bca39dec
-- title:
--   Ext Res: exists line reps
-- statement:
--   The Ext Res construction uses the exists line reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueSumHyperplaneZero.lean#L10-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueSumHyperplaneZero.lean#L10-L40

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_7c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousVanishingHyperplaneExtendStatement
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVanishingHyperplanesFactorStatement
import Definitions.hex_9e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueSumHyperplaneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.ExtRes

theorem GlobalTheory.ExtRes.exists_line_reps {k : ℕ} (S : Finset (A0 k)) (hS : ∀ w ∈ S, w ≠ 0) :
    ∃ Ls ⊆ S, (∀ b ∈ Ls, ∀ b' ∈ Ls, b ≠ b' → ∀ r : ℝ, b' ≠ r • b) ∧
      ∀ w ∈ S, ∃ l ∈ Ls, ∃ r : ℝ, w = r • l := by sorry
