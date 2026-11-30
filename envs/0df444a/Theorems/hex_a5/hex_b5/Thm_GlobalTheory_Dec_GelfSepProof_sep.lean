-- Prove2me | Theorems.hex_a5.hex_b5.Thm_GlobalTheory_Dec_GelfSepProof_sep
-- name    : GlobalTheory.Dec.GelfSepProof.sep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:21:06.59386+00:00
-- url     : https://prove2.me/theorems/a5b58591-ba68-54c1-9152-bc2ed89d20a6
-- title:
--   Gelf Sep Proof: sep
-- statement:
--   The Gelf Sep Proof construction uses the sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MultisetEq.lean#L152-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MultisetEq.lean#L152-L187

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MultisetEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.GelfSepProof
open PowerSeries

theorem GlobalTheory.Dec.GelfSepProof.sep {n : ℕ} (l l' : Fin n → ℂ) :
    (∀ k, ∑ a, ∑ b, (Formalism.REAL.Amat l ^ k) a b = ∑ a, ∑ b, (Formalism.REAL.Amat l' ^ k) a b) ↔
      ∃ s : Equiv.Perm (Fin n), l' = l ∘ s := by sorry
