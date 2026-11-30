-- Prove2me | Theorems.hex_a5.hex_39.Thm_GlobalTheory_LoopV_ExpGroup_one_add_mem_stabU
-- name    : GlobalTheory.LoopV.ExpGroup.one_add_mem_stabU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:40:04.495273+00:00
-- url     : https://prove2.me/theorems/a539881d-a5c4-5f96-b7b7-2466b360ebbe
-- title:
--   Exp Group: one add mem stab U
-- statement:
--   The Exp Group construction uses the one add mem stab U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExponentialUnipotentStabilizer.lean#L273-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExponentialUnipotentStabilizer.lean#L273-L296

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_e0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentialUnipotentStabilizer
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
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.ExpGroup
variable {K : Type} [Field K] {N : ℕ}
variable [NumberField K]
omit [NumberField K]

theorem GlobalTheory.LoopV.ExpGroup.one_add_mem_stabU {Z u : Matrix (Fin N) (Fin N) K} (hZ : Z.det ≠ 0) (hu : u ∈ lieSub Z) :
    1 + u ∈ stabU Z := by sorry
