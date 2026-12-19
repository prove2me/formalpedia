-- Prove2me | Theorems.hex_83.hex_01.Thm_UpperTheory_Esk_MinkowskiBoundLemmas_B_apply
-- name    : UpperTheory.Esk.MinkowskiBoundLemmas.B_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:59:15.961595+00:00
-- url     : https://prove2.me/theorems/830185a6-4b14-59ff-abc1-cdbe8dd955b8
-- title:
--   Minkowski Bound Lemmas: B apply
-- statement:
--   The Minkowski Bound Lemmas construction uses the B apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/AMinkP.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/AMinkP.lean#L24-L26

import Mathlib
import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Definitions.hex_e9.hex_3d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_AMinkP
import Theorems.hex_4e.hex_1a.Thm_PI_LocDualGen_FpU_B_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Module Finset
open UpperTheory UpperTheory.Esk UpperTheory.Esk.MinkowskiBoundLemmas
open scoped Classical

theorem UpperTheory.Esk.MinkowskiBoundLemmas.B_apply (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (m : Ix F → ℝ) (w : Rp F) :
    B F m w = ∑ i, m i * InfinitePlace.embedding_of_isReal w.2 (integralBasis F i) := by sorry
