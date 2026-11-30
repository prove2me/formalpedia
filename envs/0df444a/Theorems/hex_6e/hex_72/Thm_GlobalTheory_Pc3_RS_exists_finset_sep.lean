-- Prove2me | Theorems.hex_6e.hex_72.Thm_GlobalTheory_Pc3_RS_exists_finset_sep
-- name    : GlobalTheory.Pc3.RS.exists_finset_sep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:34.314801+00:00
-- url     : https://prove2.me/theorems/6e72ad04-e17e-59e4-b5d5-f1b29169de42
-- title:
--   RS: exists finset sep
-- statement:
--   The RS construction uses the exists finset sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsLastRest.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsLastRest.lean#L9-L34

import Mathlib
import Definitions.hex_f4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastRest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open GlobalTheory GlobalTheory.Pc3 GlobalTheory.Pc3.RS

theorem GlobalTheory.Pc3.RS.exists_finset_sep {X : Type*} (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W] :
    ∀ (m : ℕ) (K : Submodule ℂ W), Module.finrank ℂ K = m →
      ∃ S : Finset X, ∀ w ∈ K, (∀ s ∈ S, (w : X → ℂ) s = 0) → w = 0 := by sorry
