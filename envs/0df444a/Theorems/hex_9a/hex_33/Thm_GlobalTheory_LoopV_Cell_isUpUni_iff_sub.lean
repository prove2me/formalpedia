-- Prove2me | Theorems.hex_9a.hex_33.Thm_GlobalTheory_LoopV_Cell_isUpUni_iff_sub
-- name    : GlobalTheory.LoopV.Cell.isUpUni_iff_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:54:44.829206+00:00
-- url     : https://prove2.me/theorems/9a33da2d-8b2f-5c92-a5d8-9fe0df94c3be
-- title:
--   Cell: is Up Uni iff sub
-- statement:
--   The Cell construction uses the is Up Uni iff sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L129-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L129-L142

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

theorem GlobalTheory.LoopV.Cell.isUpUni_iff_sub (a : Matrix (Fin N) (Fin N) K) : IsUpUni a ↔ StrUp (a - 1) := by sorry
