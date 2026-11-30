-- Prove2me | Theorems.hex_b9.hex_ec.Thm_GlobalTheory_LoopV_Cell_mono_conj
-- name    : GlobalTheory.LoopV.Cell.mono_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:54:46.126701+00:00
-- url     : https://prove2.me/theorems/b9ec9b33-a4b8-57ed-bb3e-e440fda32de0
-- title:
--   Cell: mono conj
-- statement:
--   The Cell construction uses the mono conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L87-L96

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
variable {w : Matrix (Fin N) (Fin N) K} {σ : Equiv.Perm (Fin N)} {d : Fin N → K}

theorem GlobalTheory.LoopV.Cell.mono_conj (hd : ∀ i, d i ≠ 0) (hw : ∀ i j, w i j = if j = σ i then d i else 0)
    (x : Matrix (Fin N) (Fin N) K) (i j : Fin N) :
    (w * x * w⁻¹) i j = d i * x (σ i) (σ j) * (d j)⁻¹ := by sorry
