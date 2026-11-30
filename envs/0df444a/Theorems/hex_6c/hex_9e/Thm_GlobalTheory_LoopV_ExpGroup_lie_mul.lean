-- Prove2me | Theorems.hex_6c.hex_9e.Thm_GlobalTheory_LoopV_ExpGroup_lie_mul
-- name    : GlobalTheory.LoopV.ExpGroup.lie_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:54:58.715385+00:00
-- url     : https://prove2.me/theorems/6c9eaa62-7b39-5e0a-a9dd-a7151044a084
-- title:
--   Exp Group: lie mul
-- statement:
--   The Exp Group construction uses the lie mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExponentialUnipotentStabilizer.lean#L122-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExponentialUnipotentStabilizer.lean#L122-L144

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

theorem GlobalTheory.LoopV.ExpGroup.lie_mul {Z x y : Matrix (Fin N) (Fin N) K} (hZ : Z.det ≠ 0) (hx : x ∈ lieSub Z)
    (hy : y ∈ lieSub Z) : x * y ∈ lieSub Z := by sorry
