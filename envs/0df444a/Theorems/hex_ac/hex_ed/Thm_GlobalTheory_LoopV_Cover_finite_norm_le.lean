-- Prove2me | Theorems.hex_ac.hex_ed.Thm_GlobalTheory_LoopV_Cover_finite_norm_le
-- name    : GlobalTheory.LoopV.Cover.finite_norm_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:54:49.17885+00:00
-- url     : https://prove2.me/theorems/aced8478-8681-5d9f-9ad7-12d4ca3f6a42
-- title:
--   Cover: finite norm le
-- statement:
--   The Cover construction uses the finite norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L27-L33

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

theorem GlobalTheory.LoopV.Cover.finite_norm_le (Λ : Submodule ℤ E) [DiscreteTopology Λ] (r : ℝ) :
    {x : E | x ∈ Λ ∧ ‖x‖ ≤ r}.Finite := by sorry
