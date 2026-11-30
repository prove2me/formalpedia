-- Prove2me | Theorems.hex_c5.hex_87.Thm_GlobalTheory_LoopV_Cover_deepSub_mul
-- name    : GlobalTheory.LoopV.Cover.deepSub_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:54:45.395911+00:00
-- url     : https://prove2.me/theorems/c58742b7-ebf3-5c95-b6b3-229ef21b0db6
-- title:
--   Cover: deep Sub mul
-- statement:
--   The Cover construction uses the deep Sub mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L420-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L420-L427

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_93.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroup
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
open MeasureTheory Set
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cover
variable {N : ℕ} (R : Finset (Fin N × Fin N))
variable {R}
variable (R) (ι : Type)
variable {R ι}

theorem GlobalTheory.LoopV.Cover.deepSub_mul (i j : ℕ) (x y : ι → Matrix (Fin N) (Fin N) ℂ) (hx : x ∈ deepSub R ι i)
    (hy : y ∈ deepSub R ι j) : x * y ∈ deepSub R ι (i + j + 1) := by sorry
