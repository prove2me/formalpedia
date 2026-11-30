-- Prove2me | Theorems.hex_57.hex_3f.Thm_GlobalTheory_RatCount_htE_entry_le_heightGL
-- name    : GlobalTheory.RatCount.htE_entry_le_heightGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:27:41.860179+00:00
-- url     : https://prove2.me/theorems/573f196f-7875-5a0b-bb08-6d855e10ced2
-- title:
--   Rat Count: ht E entry le height GL
-- statement:
--   The Rat Count construction uses the ht E entry le height GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelativeHeightEntryLeAdelicHeightGL.lean#L22-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelativeHeightEntryLeAdelicHeightGL.lean#L22-L52

import Mathlib
import Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
import Definitions.hex_f3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelativeHeightEntryLeAdelicHeightGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.RatCount
open GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain Formalism.UG
open scoped TensorProduct NNReal

theorem GlobalTheory.RatCount.htE_entry_le_heightGL (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (N : ℕ) (γ : GL (Fin N) E) (i j : Fin N) :
    GlobalTheory.RatCount.htE F ((γ : Matrix (Fin N) (Fin N) E) i j) ≤
      GlobalTheory.AdelicU.heightGL F (Formalism.UG.bc (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR (F := F) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F)) γ) := by sorry
