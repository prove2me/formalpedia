-- Prove2me | Theorems.hex_cf.hex_a6.Thm_GlobalTheory_LoopV_Cover_pow_sub_pow_mem
-- name    : GlobalTheory.LoopV.Cover.pow_sub_pow_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:39:48.913883+00:00
-- url     : https://prove2.me/theorems/cfa620d3-a71d-5a7e-ad52-26c6d2077c00
-- title:
--   Cover: pow sub pow mem
-- statement:
--   The Cover construction uses the pow sub pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L257-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L257-L271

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
variable {A : Type} [Ring A] [Algebra ℝ A] (M : ℕ → Submodule ℝ A) (hanti : Antitone M)
  (hmul : ∀ i j x y, x ∈ M i → y ∈ M j → x * y ∈ M (i + j + 1))
include hanti hmul

theorem GlobalTheory.LoopV.Cover.pow_sub_pow_mem {j : ℕ} {x y : A} (hx : x ∈ M 0) (hy : y ∈ M 0) (h : x - y ∈ M j)
    (i : ℕ) : x ^ (i + 2) - y ^ (i + 2) ∈ M (j + 1) := by sorry
