-- Prove2me | Theorems.hex_76.hex_d1.Thm_GlobalTheory_Dec_GelfSepProof_exists_perm
-- name    : GlobalTheory.Dec.GelfSepProof.exists_perm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:42:56.243796+00:00
-- url     : https://prove2.me/theorems/76d19155-42aa-54e8-a998-b7a43604eb99
-- title:
--   Gelf Sep Proof: exists perm
-- statement:
--   The Gelf Sep Proof construction uses the exists perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MultisetEq.lean#L104-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MultisetEq.lean#L104-L116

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

theorem GlobalTheory.Dec.GelfSepProof.exists_perm {n : ℕ} (f g : Fin n → ℂ) (h : univ.val.map f = univ.val.map g) :
    ∃ s : Equiv.Perm (Fin n), g = f ∘ s := by sorry
