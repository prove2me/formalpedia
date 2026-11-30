-- Prove2me | Theorems.hex_a0.hex_ce.Thm_GlobalTheory_LoopV_ExpGroup_ent_mul
-- name    : GlobalTheory.LoopV.ExpGroup.ent_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:54:58.368337+00:00
-- url     : https://prove2.me/theorems/a0ce12d6-0f28-547e-bed7-b8526f313edc
-- title:
--   Exp Group: ent mul
-- statement:
--   The Exp Group construction uses the ent mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExponentialUnipotentStabilizer.lean#L176-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExponentialUnipotentStabilizer.lean#L176-L185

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

theorem GlobalTheory.LoopV.ExpGroup.ent_mul {J J' : Ideal (𝓞 K)} {x y : Matrix (Fin N) (Fin N) K} (hx : x ∈ ent K N J)
    (hy : y ∈ ent K N J') : x * y ∈ ent K N J := by sorry
