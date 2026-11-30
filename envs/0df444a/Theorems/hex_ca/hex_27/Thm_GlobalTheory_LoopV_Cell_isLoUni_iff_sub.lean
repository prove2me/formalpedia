-- Prove2me | Theorems.hex_ca.hex_27.Thm_GlobalTheory_LoopV_Cell_isLoUni_iff_sub
-- name    : GlobalTheory.LoopV.Cell.isLoUni_iff_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:39:58.393367+00:00
-- url     : https://prove2.me/theorems/ca275c16-3394-5c3b-8e16-f9734cc1800e
-- title:
--   Cell: is Lo Uni iff sub
-- statement:
--   The Cell construction uses the is Lo Uni iff sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L144-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L144-L157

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

theorem GlobalTheory.LoopV.Cell.isLoUni_iff_sub (a : Matrix (Fin N) (Fin N) K) : IsLoUni a ↔ StrLo (a - 1) := by sorry
