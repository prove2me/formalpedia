-- Prove2me | Theorems.hex_8b.hex_ed.Thm_GlobalTheory_LoopV_Cover_expT_sub_mem
-- name    : GlobalTheory.LoopV.Cover.expT_sub_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:40:00.163133+00:00
-- url     : https://prove2.me/theorems/8bed2990-1e61-5cfb-82be-81f598eb5b1f
-- title:
--   Cover: exp T sub mem
-- statement:
--   The Cover construction uses the exp T sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L459-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L459-L477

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

theorem GlobalTheory.LoopV.Cover.expT_sub_mem (hl : ∀ q ∈ R, q.1 < q.2)
    (hanti : Antitone (deepSub R ι)) (j : ℕ) (x y : ι → Matrix (Fin N) (Fin N) ℂ)
    (hx : x ∈ deepSub R ι 0) (hy : y ∈ deepSub R ι 0) (h : x - y ∈ deepSub R ι j) :
    (fun v => expT (x v)) - (fun v => expT (y v)) - (x - y) ∈ deepSub R ι (j + 1) := by sorry
