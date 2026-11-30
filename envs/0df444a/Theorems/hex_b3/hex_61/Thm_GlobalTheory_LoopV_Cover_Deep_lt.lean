-- Prove2me | Theorems.hex_b3.hex_61.Thm_GlobalTheory_LoopV_Cover_Deep_lt
-- name    : GlobalTheory.LoopV.Cover.Deep.lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:48:34.587647+00:00
-- url     : https://prove2.me/theorems/b361aaf3-9a2f-4f22-9c6d-4770f6a1e27f
-- title:
--   Deep: lt
-- statement:
--   The Deep construction uses the lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L398-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L398-L403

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

theorem GlobalTheory.LoopV.Cover.Deep.lt (hl : ∀ q ∈ R, q.1 < q.2) : ∀ k a c, Deep R k a c → (a : ℕ) + k < c
  := by sorry
