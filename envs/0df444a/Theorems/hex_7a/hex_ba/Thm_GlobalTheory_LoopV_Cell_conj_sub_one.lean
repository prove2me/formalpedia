-- Prove2me | Theorems.hex_7a.hex_ba.Thm_GlobalTheory_LoopV_Cell_conj_sub_one
-- name    : GlobalTheory.LoopV.Cell.conj_sub_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:25:51.944678+00:00
-- url     : https://prove2.me/theorems/7aba843a-bda4-5d0f-882d-1b7b10dd51c3
-- title:
--   Cell: conj sub one
-- statement:
--   The Cell construction uses the conj sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L159-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L159-L161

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

theorem GlobalTheory.LoopV.Cell.conj_sub_one {Z : Matrix (Fin N) (Fin N) K} (hZ : IsUnit Z.det)
    (a : Matrix (Fin N) (Fin N) K) : Z * (a - 1) * Z⁻¹ = Z * a * Z⁻¹ - 1 := by sorry
