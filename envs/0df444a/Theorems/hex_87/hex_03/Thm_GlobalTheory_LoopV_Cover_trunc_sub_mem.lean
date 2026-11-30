-- Prove2me | Theorems.hex_87.hex_03.Thm_GlobalTheory_LoopV_Cover_trunc_sub_mem
-- name    : GlobalTheory.LoopV.Cover.trunc_sub_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:39:56.498236+00:00
-- url     : https://prove2.me/theorems/870366ef-c7e3-587c-ba6d-c21b70a91bb3
-- title:
--   Cover: trunc sub mem
-- statement:
--   The Cover construction uses the trunc sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L273-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L273-L281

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

theorem GlobalTheory.LoopV.Cover.trunc_sub_mem {j : ℕ} {x y : A} (hx : x ∈ M 0) (hy : y ∈ M 0) (h : x - y ∈ M j)
    (n : ℕ) : (∑ i ∈ Finset.range (n + 2), ((i.factorial : ℝ))⁻¹ • x ^ i) -
      (∑ i ∈ Finset.range (n + 2), ((i.factorial : ℝ))⁻¹ • y ^ i) - (x - y) ∈ M (j + 1) := by sorry
