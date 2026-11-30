-- Prove2me | Theorems.hex_61.hex_80.Thm_GlobalTheory_SUCong_LevMem_intM_cT
-- name    : GlobalTheory.SUCong.LevMem.intM_cT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:17:05.744014+00:00
-- url     : https://prove2.me/theorems/6180c86e-0422-58cb-b1f7-6993dff21578
-- title:
--   Lev Mem: int M c T
-- statement:
--   The Lev Mem construction uses the int M c T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapMemSkewTrace.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapMemSkewTrace.lean#L13-L15

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapMemSkewTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong GlobalTheory.SUCong.LevMem
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.SUCong.LevMem.intM_cT (S : Subring A) (σ : A →+* A) (hσ : ∀ s ∈ S, σ s ∈ S) {M : Matrix n n A}
    (hM : ∀ i j, M i j ∈ S) : ∀ i j, Formalism.UG.cT σ M i j ∈ S := by sorry
