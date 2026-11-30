-- Prove2me | Theorems.hex_b2.hex_6d.Thm_GlobalTheory_LoopV_Cell_mem_lieU_ptMat
-- name    : GlobalTheory.LoopV.Cell.mem_lieU_ptMat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:39:59.61723+00:00
-- url     : https://prove2.me/theorems/b26d3400-e868-53bf-8064-33637465f701
-- title:
--   Cell: mem lie U pt Mat
-- statement:
--   The Cell construction uses the mem lie U pt Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L273-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L273-L296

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

theorem GlobalTheory.LoopV.Cell.mem_lieU_ptMat (p : Point K N) (x : Matrix (Fin N) (Fin N) K) :
    x ∈ lieU (ptMat p) ↔ ∀ i j, (i, j) ∉ roots (ptMat p) → x i j = 0 := by sorry
