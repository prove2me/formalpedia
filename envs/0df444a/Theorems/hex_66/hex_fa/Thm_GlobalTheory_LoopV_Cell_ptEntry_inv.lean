-- Prove2me | Theorems.hex_66.hex_fa.Thm_GlobalTheory_LoopV_Cell_ptEntry_inv
-- name    : GlobalTheory.LoopV.Cell.ptEntry_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:47:06.22341+00:00
-- url     : https://prove2.me/theorems/66fa81d4-e2ea-4c9b-8bc3-e9823213fa41
-- title:
--   Cell: pt Entry inv
-- statement:
--   The Cell construction uses the pt Entry inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L11-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L11-L50

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LoopV.Cell.ptEntry_inv (bs : List (K × ℕ)) (h : ∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) :
    ∃ f : ℕ → ℕ, ∀ i, i < (bs.map Prod.snd).sum → f i < (bs.map Prod.snd).sum ∧ f (f i) = i ∧
      ptEntry bs i (f i) ≠ 0 ∧ ∀ j, j ≠ f i → ptEntry bs i j = 0 := by sorry
