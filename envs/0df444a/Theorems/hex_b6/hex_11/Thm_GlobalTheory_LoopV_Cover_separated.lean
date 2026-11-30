-- Prove2me | Theorems.hex_b6.hex_11.Thm_GlobalTheory_LoopV_Cover_separated
-- name    : GlobalTheory.LoopV.Cover.separated
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:54:35.464051+00:00
-- url     : https://prove2.me/theorems/b6117800-b08b-5ac4-86ad-ad4b1004f212
-- title:
--   Cover: separated
-- statement:
--   The Cover construction uses the separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L35-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L35-L66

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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem GlobalTheory.LoopV.Cover.separated (Λ : Submodule ℤ E) [DiscreteTopology Λ] (W : Submodule ℝ E)
    (hW : W ≤ Submodule.span ℝ {x | x ∈ Λ ∧ x ∈ W}) :
    ∃ ε > 0, ∀ x ∈ Λ, ∀ w ∈ W, ‖x + w‖ < ε → x ∈ W := by sorry
